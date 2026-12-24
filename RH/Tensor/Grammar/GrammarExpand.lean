module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Grammar.GrammarReset
public import RH.Tensor.Diagonal.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The catalog for a compression round

Let the width parameter be `w`, and write `W = 2*w` for the patch width.

* Parts touching a terminal or having any positive temperature are left
  geometrically alone. They cool by one degree, with zero exponent increment.
* All others use the patch expansion. Deposit heat on the alternatives
  near either extreme of the exponent window. The logarithmic state
  count at temperature `h` stays within a bound linear in `(h+1)*w`.
* Introduce three charges: old volume, the denominator cost, and the new exponent.
  This selects precisely the terms in `Combined`.
* The two inequalities in the gate give one bound for all marked parts
  and for the depth of the new exponent.

Here we set this up and check all the local bounds. Global (bundle) estimates
are handled separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor. -/
structure Params where
  a : ℕ
  K : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*(p.K+1)

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Twice the cost of one marked part. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- The local state count already covers all four directed ports per vertex. -/
def C := p.F*(12*p.K)

theorem port_budget : 4*p.F + 4 ≤ p.C := by
  have hf : 0 < p.F := by unfold F; omega
  have h := Nat.mul_le_mul_left p.F (Nat.mul_le_mul_left 12 p.kpos)
  unfold C
  omega

/-- Use the same scale on both sides of zero. -/
def L := 8*p.B*(p.C+2)

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

theorem qpos : 0 < p.q :=
  Nat.mul_pos (Nat.mul_pos (by decide) p.apos) (Nat.succ_pos _)

theorem bpos : 0 < p.B :=
  Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)
    (Nat.pow_pos p.qpos))

theorem window_size : 2*(12000*p.K+3) < p.L := by
  have c : 12000*p.K ≤ p.C := by
    calc
      _ = 1000*(12*p.K) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact lt_of_lt_of_le (show 2*(12000*p.K+3) < 8*(p.C+2) by omega)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p.bpos))

/-- One charge per wide part, on either side of the narrow interval. -/
def marked (w : ℕ) (e : ℤ) : ℕ :=
  if -(p.L:ℤ) * patchBits w < 2*e ∧ e < (p.L:ℤ) * patchBits w then 0 else 1

end Params

/-! ## Gate extension -/

variable {D : Type}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

theorem GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (ha : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent, add_comm]
  simpa [h.top, h.zero] using ha G.τ

inductive Field3
  | vol | deficit | exponent
  deriving DecidableEq

instance : Fintype Field3 :=
  ⟨{.vol, .deficit, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field3

theorem extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 3 := by
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Field3),
    show Fintype.card Field3 = 3 from by decide]

def three (old : D → ℤ) (v r e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .deficit => r
  | .inr .exponent => e

theorem three_bound {A : ℤ} {old : D → ℤ} {v r e : ℤ}
    (h : ∀ d, |old d| ≤ A) (hv : |v| ≤ A) (hr : |r| ≤ A) (he : |e| ≤ A) :
    ∀ d, |three old v r e d| ≤ A := by
  rintro (d|f)
  · exact h d
  · cases f <;> assumption

namespace Params

variable (p : Params)

def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := three G.slope 0 (-1) 1
  limit := three G.limit N (lossUnit p.C (patchBits w)* (N:ℤ)) 0
  τ := .inr .exponent

def tariff (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  three old m (denom e - old G.τ) (old G.τ + e)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 4*(p.C+2) * patchBits w * N

theorem gate_ok {w N S : ℕ} {G : CostGate D}
    (h : GateOK G S) (hw : 0 < w) (hd : p.depth w N ≤ S) :
    GateOK (p.gate w N G) S := by
  have hN : N ≤ S := (Nat.le_mul_of_pos_left _
    (show 0 < 4*(p.C+2) * patchBits w by unfold patchBits; positivity)).trans hd
  refine ⟨three_bound h.slope (by simp) (by simp) (by simp),
    three_bound h.limit (by simpa) ?_ (by simp), rfl, rfl⟩
  rw [abs_of_nonneg (by positivity)]
  change ((4*(p.C+2)*patchBits w:ℕ):ℤ)*N ≤ S
  exact_mod_cast hd

section
variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

theorem exponent_sum :
    (p.gate w N G).exponent j (∑ i, tariff G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent, gate, tariff, three, Finset.sum_add_distrib, add_assoc]

private theorem forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔
      (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .deficit) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun d => h _,h _,h _,h _⟩, ?_⟩
  rintro ⟨h,_,_,_⟩ (d|f)
  · exact h d
  · cases f <;> assumption

theorem accept_sum :
    (p.gate w N G).Accept j (∑ i, tariff G (old i) (m i) (e i)) ↔
    G.Accept j (∑ i, old i) ∧ (∑ i, m i) ≤ N ∧
      Combined p.C (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept, forall_fields]
  simp only [Finset.sum_apply, gate, tariff, three, zero_mul, add_zero, one_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib,
    CostGate.Accept, Combined, CostGate.exponent]
  simp only [neg_mul, one_mul, ← Nat.cast_sum, ← Nat.cast_mul, Int.ofNat_le]
  apply and_congr Iff.rfl
  omega

end

/-! ## Single-window bounds -/

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

/-- Estimate on the volume coming from one part. -/
def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * p.marked w e

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.L:ℤ)+p.L) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

theorem wide (h : Ready U w Z n) (r : U.R) :
    (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))

private def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs, ← d.tab_row, observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

private theorem cooled_shrink (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (cooled p d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  have key : p.q * (cooled p d).mass p.q ≤ d.mass p.q + p.q * p.K := by
    change p.q * (Multiset.tab fun v => p.q ^ (g v - 1)).sum ≤ _
    rw [Multiset.sum_tab, Finset.mul_sum, old]
    calc
      _ ≤ ∑ v, (p.q ^ g v + p.q) := Finset.sum_le_sum fun v _ => by
        cases g v with
        | zero => simp
        | succ i => simp [pow_succ']
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          Fintype.card_eq_nat_card, d.card, mul_comm d.size]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  refine key.trans ?_
  rcases hf with hf | ⟨v,hv⟩
  · rw [add_mul]
    refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    rw [q, mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hf)
  · have hp : p.q ≤ d.mass p.q := by
      rw [old]
      exact (Nat.le_self_pow (show g v ≠ 0 from hv.ne') _).trans
        (Finset.single_le_sum (f := fun i => p.q ^ g i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _) ?_
    rw [add_mul, Nat.mul_succ]
    omega

private theorem cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (cooled p d) where
  lower := by
    rw [neg_mul]
    exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v) + 1 ≤ 1000 * (U.heat (d.row v) - 1 + 1)
    omega
  shrink := (cooled_shrink p d hf).trans (by unfold allowance; omega)

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.L (patchBits w))

private def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
  }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := by
    refine Eq.trans ((observations_eq_zero ..).mpr (fun _ _ => rfl)) ?_
    exact (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.marked w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

private theorem mild {e : ℤ} (h : p.marked w e = 0) :
    -(p.L:ℤ) * patchBits w < 2*e ∧ e < (p.L:ℤ) * patchBits w := by
  simpa [marked] using h

private theorem fresh_bounds : p.AltBounds w (fresh p d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    have := t.size
    have := d.k_le
    omega
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤
      2^(1000*((if _ then _ else _) + 1) * patchBits w)
    split
    · rename_i h
      exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    · exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split
    · rw [pow_zero, mul_one]
      refine le_trans (Nat.mul_le_mul_left _ t.size) ?_
      have : 4*p.a*(3*d.k) = p.rate*d.k := by unfold rate; ring
      omega
    · rename_i he
      have : t.n ≤ 12*p.K := by
        have := t.size
        have := d.k_le
        have := d.small
        omega
      refine le_trans ?_ (Nat.le_add_left ..)
      refine le_trans ?_ (Nat.le_mul_of_pos_right p.damage (Nat.pos_of_ne_zero he))
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)).trans ?_
      exact le_of_eq (by unfold damage; ring)

end

/-! ## Catalog assembly -/

def CanPatch (w : ℕ) := Patch.CanExpand p.K p.L (patchBits w)

private theorem alternatives (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2 * patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1, fun _ => cooled p d, Nat.one_le_pow _ _ (by decide),
      fun _ => cooled_bounds p h d hf, fun y => ?_⟩
    change _ = ∑ _i : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  push Not at hf
  have hd : d.terms = 0 := by omega
  have hc (v : d.W.V) : (d.rule v).Small (patchBits w) :=
    h.clean (d.row v) (by have := hf.2 v; omega)
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small)
    d.W.G d.rule hc (d.k_pos hd) d.W.stub d.W.inj d.W.fixed
  exact ⟨c, fun i => fresh p d hd (t i) (ht i), hc,
    fun i => fresh_bounds p d hd (t i) (ht i), he⟩

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = tariff G d.cost (d.mass p.q) (A.alt d i).e

/-! ## Updating local invariants -/

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.L+p.L)*patchBits w

namespace Correct

variable {p} {G : CostGate D} {A : U.Catalog (Extended D)}
    (h : p.Correct w Z n G A)
include h

theorem size {x : Fin b → Bool} (c : A.output.Cfg x) :
    c.rows.card ≤ 12 * n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,hj⟩ := A.surj P c rfl
  calc
    _ = ∑ i, (A.alt (P.d i) (j i)).size :=
      (congrArg (fun u => u.rows.card) hj.symm).trans (A.size P j)
    _ ≤ ∑ i, 12 * (P.d i).size :=
      Finset.sum_le_sum fun i _ => (h.alt _ _).size
    _ ≤ _ := by
      rw [← Finset.mul_sum, P.size]
      exact Nat.mul_le_mul_left _ (h.ready.size _)

theorem tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have hd : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have ht : Nat.card A.Tag ≤ 2^w * 2^(2 * patchBits w) :=
    card_semidirect hd fun d => (Nat.card_fin _).trans_le (h.count d)
  have hv (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w :=
    (h.alt t.1 t.2).size.trans ((Nat.mul_le_mul_left _ t.1.small).trans
      (hw.trans Nat.lt_two_pow_self.le))
  refine (card_semidirect ht hv).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)

omit h in
private theorem full_records {E : Type} {L : Deck b E} {t m k : ℕ}
    (hc : Nat.card L.R ≤ m)
    (hs : ∀ r, L.heat r ≤ t → Nat.card (L.rule r).state ≤ k) :
    Nat.card {r // L.full.heat r ≤ t} ≤ m*k := by
  let e : {r // L.full.heat r ≤ t} ≃
      ((r : {r // L.heat r ≤ t}) × (L.rule r.1).state) := {
    toFun r := ⟨⟨r.1.1,r.2⟩,r.1.2⟩
    invFun s := ⟨⟨s.1.1,s.2⟩,s.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e]
  exact card_semidirect
    ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc)
    (fun r => hs _ r.2)

theorem records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(4096*w)) := by
  have hs (r : A.output.R) (hr : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hr))))
  refine (full_records (h.tiles hw) hs).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; ring_nf; omega)

theorem desc_mass (d : U.Desc) : d.mass p.q ≤ p.K * p.q^p.K := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.mass, Knit.mass, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab]
  calc
    _ ≤ ∑ _v : d.W.V, p.q^p.K :=
      Finset.sum_le_sum fun _ _ => Nat.pow_le_pow_right p.qpos (h.ready.heat _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact Nat.mul_le_mul_right _ d.small

theorem desc_cost (d : U.Desc) (f : D) : |d.cost f| ≤ (p.K:ℤ)*Z := by
  let := Fintype.ofFinite d.W.V
  rw [Desc.cost, Knit.cost, ← d.tab_row, Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _v : d.W.V, (Z:ℤ) := Finset.sum_le_sum fun _ _ => h.ready.charge _ _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, d.card]
      exact_mod_cast Nat.mul_le_mul_right Z d.small

theorem charge_bound (hz : p.buffer w ≤ Z) (d : U.Desc) (i : A.J d) (f : Extended D) :
    |A.charge d i f| ≤ ((p.K:ℤ)+2)*Z := by
  unfold buffer at hz
  have he : |(A.alt d i).e| ≤ Z := by
    apply abs_le.mpr
    constructor
    · refine le_trans ?_ (h.alt d i).lower
      rw [neg_mul, neg_le_neg_iff]
      exact_mod_cast (Nat.mul_le_mul_right (patchBits w)
        (Nat.le_add_right _ p.L)).trans (show (p.L+p.L)*patchBits w ≤ Z by omega)
    · refine (h.alt d i).upper.trans ?_
      exact_mod_cast (show (p.L+p.L)*patchBits w ≤ Z by omega)
  rw [h.charge, tariff, add_mul]
  have hn : (0:ℤ) ≤ p.K * Z := by positivity
  refine three_bound (fun f => (h.desc_cost d f).trans (by omega)) ?_ ?_ ?_ _
  · rw [abs_of_nonneg (by positivity)]
    have := h.desc_mass d
    omega
  · have cost := h.desc_cost d G.τ
    unfold denom
    rw [abs_le] at he cost ⊢
    omega
  · exact (abs_add_le ..).trans (add_le_add (h.desc_cost ..) (he.trans (by omega)))

theorem well (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (4096*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]
      push_cast
      exact h.charge_bound hz _ _ _
    · rw [e, Pi.zero_apply, abs_zero]
      positivity
  records := h.records hw

/-! ## Factor bounds for clipping -/

omit h in
private theorem factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (hs : ∀ v, (r v).Small (p.bits w)) (hc : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  refine (Map.abs_partition_le _ _ _ _ hs).trans ?_
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits, mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p.F hc)

theorem factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p := p) d.W d.rule (fun _ => p.wide h.ready _)
    ((d.card.trans_le d.small).trans (by omega)) y

theorem factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y

theorem factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ ((show 2 ≤ 4*p.F+4 by omega).trans p.port_budget)))

end Correct

/-! ## Joint use of local bounds -/

variable {I : Type} [Fintype I]
    {N : ℕ} {G : CostGate D} {j : ℤ}

/-- Joint numerical estimate. `I` indexes all parts, `Y` indexes data
assignments. Both old and new evaluations are expressed as sums over
data, and factor over parts. Assume the old charge passes and the
volume is within budget. -/
theorem joint_value [DecidableEq I] {Y : Type} [Fintype Y]
    {J : I → Type} [∀ i, Fintype (J i)]
    (q : I → D → ℤ) (m : I → ℕ) (e : (i : I) → J i → ℤ)
    (x : Y → I → ℤ) (v : Y → (i : I) → J i → ℤ)
    (hw : 0 < w)
    (ha : G.Accept j (∑ i, q i))
    (hm : ∑ i, m i ≤ N)
    (hc : Fintype.card I ≤ N)
    (hy : Fintype.card Y ≤ 2^(4 * p.bits w * N))
    (hj : ∀ i, Fintype.card (J i) ≤ 2^(p.C * patchBits w))
    (hx : ∀ y i, |x y i| ≤ 2^(p.C * patchBits w))
    (hv : ∀ y i z, |v y i z| ≤ 2^(p.C * patchBits w))
    (hex : ∀ y i, (x y i : ℝ) = ∑ z, (2:ℝ) ^ e i z * v y i z) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (∑ i, q i) * ((∑ y, ∏ i, x y i : ℤ) : ℝ))
      (∑ z : ∀ i, J i, (p.gate w N G).coeff j
        (∑ i, tariff G (q i) (m i) (e i (z i))) *
        ((∑ y, ∏ i, v y i (z i) : ℤ) : ℝ)) := by
  classical
  simp_rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Near.sum_budget (n := p.C * patchBits w * N)
    (k := 4 * p.bits w * N) ?_ (by simpa using hy) ?_
  · intro y _
    have h := combined_product p.C (patchBits w) N (G.exponent j (∑ i, q i)) e (v y)
      (fun i => (x y i : ℝ)) (Nat.mul_pos (by decide) hw)
      hc hj (fun i => by exact_mod_cast hx y i) (hv y) (hex y)
    rw [Finset.sum_filter] at h
    simp only [CostGate.coeff, accept_sum, exponent_sum,
      ha, hm, true_and, ↓reduceIte, ite_mul, zero_mul]
    rw [Int.cast_prod]
    exact h
  · rw [bits, ← add_mul, ← mul_assoc 4 p.F, ← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p.port_budget)

/-- Joint expense accounting. -/
theorem joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N)
    (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (hd : d ≤ 0)
    (hclip : Combined p.C (patchBits w) N d e)
    (hlocal : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * p.marked w (e i)) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  let F : ℤ := lossUnit p.C (patchBits w)
  have hF : 0 < F := by unfold F lossUnit patchBits; positivity
  have fee : (p.L:ℤ)*patchBits w = 2*(F*p.B) := by
    unfold L F lossUnit
    push_cast
    ring
  -- Each marked term costs at least half a window in absolute value.
  have loc (i : I) : F*p.B*↑(p.marked w (e i)) ≤ e i + 2*denom (e i) := by
    unfold marked denom
    rw [neg_mul,fee]
    split <;> simp only [Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] <;> omega
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => loc i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at all
  obtain ⟨cost,top⟩ := hclip
  change (∑ i, denom (e i)) - d ≤ F*N at cost
  constructor
  · have paid : p.damage * ∑ i, p.marked w (e i) ≤ N := by
      rw [← Int.ofNat_le, Int.natCast_mul]
      apply le_of_mul_le_mul_left _ (show 0 < 2*F by positivity)
      rw [B,Nat.cast_mul,Nat.cast_ofNat] at all
      linarith only [all,cost,top,hd]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [mul_assoc 4 p.a (∑ i, m' i)] at h
    omega
  · have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => le_max_left (-e i) (0:ℤ)
    change ∑ i, -e i ≤ ∑ i, denom (e i) at h
    rw [Finset.sum_neg_distrib] at h
    rw [show (p.depth w N:ℤ) = F*N by unfold F depth lossUnit; push_cast; rfl]
    omega

end Params

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
