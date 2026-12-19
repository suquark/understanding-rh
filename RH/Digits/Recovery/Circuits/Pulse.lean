module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Low.TurnLoop
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Digits.Recovery.Circuits.Square
public import RH.Digits.Recovery.Signals.CircuitGates

public import RH.Digits.Recovery.Circuits.Spec
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs
import RH.Digits.Recovery.Circuits.Square
import RH.Digits.Recovery.Circuits.CircuitOps
import RH.Digits.Recovery.Geometry.BinGeometry
import RH.Tactics.Pulse
import RH.Digits.Arithmetic.Width

/-!
# Building the filtered multiplication circuit

The digit circuit uses a rational scale. The split routines below receive
the explicit generators of their input cells and the rational cuts of their fan.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Split both fixed left factors once, then iterate the two branches.
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

/-- Unit increment of log width. -/
def step : ℝ := Real.log p.B ^ 4 / 10

/-- Birth error allowed for one vector fan split. -/
def fanFee (n : ℕ) : ℝ := n * (1 / p.W + 1 / p.W)

/-- Birth error allowed for one vector gap split (or for a whole branch). -/
def fee (n : ℕ) : ℝ := n * (1 / p.B ^ 160 + 1 / p.B ^ 160)

/-- Large-`B` assumption for width estimates. -/
def Room : Prop := 10 ^ 8 ≤ Real.log p.B

theorem step_nonneg : 0 ≤ step p := by
  unfold step
  positivity

variable {p}

namespace Room
variable (h : Room p)
include h

theorem log : Real.log p.B ≤ step p := by
  scl -generic unfold [step, Room] only [h]

theorem fan : 10000 * Real.log p.W ^ 2 ≤ step p := by
  pulse_bound p unfold [step, Room] [h]

theorem gap : 1000 * Real.log p.B ≤ step p := by
  scl -generic unfold [step, Room] only [h]

theorem two : Real.log 2 ≤ step p := by
  exact le_trans (by pulse_bound p) h.log

theorem bins : Fintype.card p.Bin ≤ Real.exp (step p) := by
  exact p.card_bin_le.trans (by pulse_bound p unfold [step, Room] [h])

theorem fits {d : ℕ} (hd : d ≤ 10 * p.k) : d * step p ≤ p.B ^ 4 := by
  pulse_bound p unfold [step, Room] [h, hd]

end Room

variable (p)

theorem fee_nonneg (n : ℕ) : 0 ≤ fee p n := by
  have := p.B_pos
  unfold fee
  positivity

theorem fee_branch (n : ℕ) :
    (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n ≤
      fee p n - (fanFee p n + fanFee p n) := by
  pulse_bound p unfold [fanFee, fee] [p.card_bin_le]

theorem fee_total (n : ℕ) : p.k * (3 * fee p n) ≤ n / p.B ^ 120 := by
  pulse_bound p unfold [fee]

/-- Log width allowance of `d` units. -/
def allowance (d : ℕ) : ℝ := d * step p

theorem allowance_nonneg (d : ℕ) : 0 ≤ allowance p d :=
  mul_nonneg (Nat.cast_nonneg _) (step_nonneg _)

theorem allowance_mono : Monotone (allowance p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_nonneg _)

theorem allowance_succ (d : ℕ) : allowance p (d + 1) = allowance p d + step p := by
  simp [allowance, add_mul]

variable {n : ℕ} {E R : Type} [Ring R]

/-- Width budget for a paired signal. -/
def Width (x : Sig n E (R × R)) (d : ℕ) : Prop :=
  Narrow x (allowance p d)

namespace Width

variable {p} {x y : Sig n E (R × R)} {a b : ℕ}

theorem mono (hx : Width p x a) (hab : a ≤ b) : Width p x b := by
  have e := allowance_mono p hab
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem start (h : Room p) (hx : Narrow x (Real.log p.B)) : Width p x 1 := by
  have e : Real.log p.B ≤ allowance p 1 := by simpa [allowance] using h.log
  exact fun i j => ⟨(hx i j).1.mono e, (hx i j).2.mono e⟩

theorem finish (hx : Width p x (10 * p.k)) : Narrow x (p.k * Real.log p.B ^ 4) := by
  have e : allowance p (10 * p.k) = p.k * Real.log p.B ^ 4 := by
    unfold allowance step
    push_cast
    ring
  rwa [← e]

theorem scramble (hx : Width p x a) (π : E → Equiv.Perm (Fin n)) :
    Width p (scramble π x) a :=
  fun i j => hx ((π j).symm i) j

theorem sub (hx : Width p x a) (hy : Width p y a) (h : Room p) :
    Width p (x - y) (a + 1) := by
  have e := add_le_add_right h.two (allowance p a)
  intro i j
  rw [allowance_succ]
  exact ⟨((hx i j).1.sub_same (hy i j).1).mono e,
    ((hx i j).2.sub_same (hy i j).2).mono e⟩

theorem mul (hx : Width p x a) (hy : Width p y b) :
    Width p (x * y) (a + b) := by
  have e : allowance p (a + b) = allowance p a + allowance p b := by simp [allowance, add_mul]
  intro i j
  rw [e]
  exact ⟨(hx i j).1.mul (hy i j).1, (hx i j).2.mul (hy i j).2⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → Sig n E (R × R)}
    (hf : ∀ k ∈ s, Width p (f k) a) (hs : s.card ≤ Real.exp (step p)) :
    Width p (∑ k ∈ s, f k) (a + 1) := by
  intro i j
  simp only [allowance_succ, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  exact ⟨.sum_of_card (fun k hk => (hf k hk i j).1) hs,
    .sum_of_card (fun k hk => (hf k hk i j).2) hs⟩

end Width
end

open Birth
open Fan.IntegerPad (Pass)
open scoped Classical

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

abbrev Duo (K : Type) [Field K] := 𝓞 K × 𝓞 K

abbrev Vec (K : Type) [Field K] (n : ℕ) := Fin n → Duo K

/-- Unpack a packet. -/
def packet {I : Type} (y : E → I → Vec K n) (i : I) : Sig n E (Duo K) :=
  fun l e => y e i l

def vec₁ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).1 l
def vec₂ (y : E → Vec K n × Vec K n) : Sig n E (Duo K) := fun l e => (y e).2 l

def pull (f : Hom S T) (x : Sig n S.E (Duo K)) : Sig n T.E (Duo K) := fun l => x l ∘ f

structure Packets (W : Walls p) (S : State) (U : Cell) (x : Sig n S.E (Duo K))
    (d : ℕ) (y : S.E → p.Bin → Vec K n) : Prop where
  total : ∑ i, packet y i = x
  held (i) : Held S.view (U ⊔ W.poly i) (packet y i)
  width (i) : Width p (packet y i) d

/-- The scale is a natural number. The two passes below use that same
scale, including every subsequent extension of the label set. -/
structure Toolkit (K : Type) [Field K] [NumberField K] [IntegralChart K]
    (W : Walls p) (B : ℕ) : Prop where
  room : Room p
  scale : ((B:ℚ):ℝ) = p.B
  fan {S : State} {U n x d} (s : Finset ExactSites.Coord) :
    Cell.hull (s.image ExactSites.point) = U →
    Held S.view U x → Width p x d → d ≤ 10 * p.k →
    Pass.Exec (Fan.PulseCode.packets B p.count s n)
      (fun e => Fan.PulseCode.vector (Function.swap x e))
      (Pass.entries Fan.PulseCode.vector) (fanFee p n) (S:=S)
      (fun T f (y : T.E → p.Bin → Vec K n) => Packets W T U (pull f x) (d + 1) y)
  gap {S : State} {n x d} : Held S.view p.Kcom x → Width p x d → d ≤ 10 * p.k →
    Pass.Exec (Fan.PulseCode.gap B n)
      (fun e => Fan.PulseCode.vector (Function.swap x e))
      (Pass.double Fan.PulseCode.vector) (fee p n) (S:=S)
      (fun T f (y : T.E → Vec K n × Vec K n) =>
        Gap p T.view (pull f x) (vec₁ y) (vec₂ y) ∧
          Width p (vec₁ y) (d + 1) ∧ Width p (vec₂ y) (d + 1))

theorem toolkit [NumberField K] [IntegralChart K] {B : ℕ} (hr : Room p) (eB : (B:ℝ) = p.B) {m : ℕ}
    (hm : widthCoordCost K ≤ m) (hB : (Fan.fieldCut K m:ℝ) ≤ p.B) :
    ∃ W : Walls p, Toolkit K W B ∧ ExactSites.Surface W := by
  have hc : p.count ≤ p.W := by pulse_bound p [p.card_bin, p.card_bin_le]
  have hW : (Fan.fieldCut K m:ℝ) ≤ p.W := hB.trans (by pulse_bound p)
  have large : 10000 ≤ p.W := le_trans (by exact_mod_cast Fan.fieldCut_lower K m) hW
  have hb : ((B:ℚ):ℝ) = p.B := by rwa [Rat.cast_natCast]
  let wall := fun i => (p.fan.sides i).biUnion (Fan.tips p.W)
  refine ⟨⟨wall, Fan.wall_bound large p.fan⟩, ⟨hr, hb, ?_, ?_⟩, fun _ => rfl⟩
  · intro S U n x d sites hs hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.W := (hr.fits hd).trans (by pulse_bound p)
    have inc : allowance p d + 10000 * Real.log p.W ^ 2 ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.fan _
    let row (u : S.E → 𝓞 K) (T : State) (f : Hom S T) (y : T.E → p.Bin → 𝓞 K) :=
      (∀ e, ∑ j, y e j = u (f e)) ∧
      (∀ j, T.center.HoldsOn ↑(U ⊔ Cell.hull (wall j)) (fun e => y e j)) ∧
      ∀ e j, WidthLE (y e j) (allowance p d + 10000 * Real.log p.W ^ 2)
    have both := Fan.PulseCode.columns_ok (S:=S) (Fan.PulseCode.sectors B p.count sites)
      (fun i e => chartIntegral K (lead x i e)) (fun i e => chartIntegral K (full x i e))
      (Pass.entries (ι:=p.Bin) (chartIntegral K)) (funext fun _ => map_zero _) (1 / p.W)
      (fun i => row (lead x i)) (fun i => row (full x i))
      (fun i T f => Fan.PulseCode.sectors_ok hm hW hb hc T U sites hs (lead x i ∘ f) hl hu
        (fun _ => (wx i _).1) ((hx.lead i).pull f.map))
      (fun i T f => Fan.PulseCode.sectors_ok hm hW hb hc T U sites hs (full x i ∘ f) hl hu
        (fun _ => (wx i _).2) ((hx.full i).pull f.map))
    refine both.write Fan.PulseCode.transpose Fan.PulseCode.transpose (fun _ => rfl) ?_
    intro T f z hz
    constructor
    · funext i e
      simp only [Finset.sum_apply]
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact (hz i).1.1 e
      · rw [Prod.snd_sum]
        exact (hz i).2.1 e
    · exact fun j i => ((hz i).1.2.1 j).pair ((hz i).2.2.1 j)
    · exact fun j i e => ⟨((hz i).1.2.2 e j).mono inc, ((hz i).2.2.2 e j).mono inc⟩
  · intro S n x d hx wx hd
    have hl := allowance_nonneg p d
    have hu : allowance p d ≤ p.B ^ 4 := hr.fits hd
    have inc : allowance p d + 1000 * Real.log p.B ≤ allowance p (d + 1) := by
      rw [allowance_succ]
      exact add_le_add_right hr.gap _
    let row (u : S.E → 𝓞 K) (T : State) (f : Hom S T) (y : T.E → 𝓞 K × 𝓞 K) :=
      (∀ e, (y e).1 + (y e).2 = u (f e)) ∧
      T.center.HoldsOn p.Kup (fun e => (y e).1) ∧
      T.center.HoldsOn p.Kdown (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (allowance p d + 1000 * Real.log p.B)) ∧
      ∀ e, WidthLE (y e).2 (allowance p d + 1000 * Real.log p.B)
    have both := Fan.PulseCode.columns_ok (S:=S) (Fan.PulseCode.halves B)
      (fun i e => chartIntegral K (lead x i e)) (fun i e => chartIntegral K (full x i e))
      (Pass.double (chartIntegral K)) (Prod.ext (map_zero _) (map_zero _)) (1 / p.B^160)
      (fun i => row (lead x i)) (fun i => row (full x i))
      (fun i T f => Fan.PulseCode.halves_ok hm hB hb T (lead x i ∘ f) hl hu
        (fun _ => (wx i _).1) ((hx.lead i).pull f.map))
      (fun i T f => Fan.PulseCode.halves_ok hm hB hb T (full x i ∘ f) hl hu
        (fun _ => (wx i _).2) ((hx.full i).pull f.map))
    refine both.write Fan.PulseCode.sides Fan.PulseCode.sides (fun _ => rfl) ?_
    intro T f z hz
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · funext i e
      exact Prod.ext ((hz i).1.1 e) ((hz i).2.1 e)
    · exact fun i => (hz i).1.2.1.pair (hz i).2.2.1
    · exact fun i => (hz i).1.2.2.1.pair (hz i).2.2.2.1
    · exact fun i e => ⟨((hz i).1.2.2.2.1 e).mono inc, ((hz i).2.2.2.2.1 e).mono inc⟩
    · exact fun i e => ⟨((hz i).1.2.2.2.2 e).mono inc, ((hz i).2.2.2.2.2 e).mono inc⟩

/-! ### One branch -/

variable {W : Walls p} {d : ℕ}

/-- Width bound used for the final fork, but we meet it even at earlier stages. -/
def target (p : Params q) : ℝ := p.k * Real.log p.B ^ 4

/-- A sum over bins adds one unit of log width. -/
theorem Room.sum (h : Room p) {s : Finset p.Bin} {x : p.Bin → Sig n E (Duo K)}
    (hx : ∀ i, Width p (x i) d) :
    Width p (∑ i ∈ s, x i) (d + 1) :=
  .sum (fun i _ => hx i)
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h.bins)

/-- A previously split factor remains usable, with its original cells and
width, after any later operation on the state. -/
theorem Packets.later {U : Cell} {X : Sig n S.E (Duo K)}
    {z : S.E → p.Bin → Vec K n} (hz : Packets W S U X d z) (f : Hom S T) :
    Packets W T U (pull f X) d (z ∘ f) := by
  refine ⟨?_, fun j i => (hz.held j i).pull f.map, fun j i e => hz.width j i (f e)⟩
  funext i e
  have hv := congrFun (congrFun hz.total i) (f e)
  simp only [Finset.sum_apply] at hv ⊢
  exact hv

/-- Only the right factor and the products are split in a branch. -/
def rightCost (p : Params q) (n : ℕ) : ℝ :=
  fanFee p n + (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n

variable [NumberField K] [IntegralChart K] {B : ℕ}

open Fan.PulseCode (Sector Side Table)

def DisplaysBranch (x : E → Sector p.count n (Duo K))
    (z : E → Side p.count n (Duo K)) (b : Branch p n E (Duo K)) : Prop :=
  (∀ e i l, b.x i l e = x e i l) ∧
  (∀ e i l, b.y i l e = (z e).2.1 i l) ∧
  ∀ e i j k l, b.w i j k l e = (z e).2.2 (i,j) k l

/-- The left factors were split at the beginning. The second and third
components of the answer preserve every entry needed after the last step. -/
theorem Toolkit.with_left (tk : Toolkit K W B)
    (eB : (B:ℝ) = p.B) (ld : 1 ≤ d) (hd : d < p.k)
    {X Y : Sig n S.E (Duo K)} {U : Cell} (hU : p.Kcom ≤ U)
    {x : S.E → p.Bin → Vec K n} (hx : Packets W S U X 3 x)
    (hY : Held S.view p.Kup Y) (wY : Width p Y (10 * d)) :
    Pass.Exec (Fan.PulseCode.right B p.count n (d+1)) (S:=S)
      (fun e => (Pass.entries Fan.PulseCode.vector (x e),
        Fan.PulseCode.vector (Function.swap Y e)))
      Fan.PulseCode.printed (rightCost p n) (fun T f z =>
        Width p (Function.swap (Prod.fst ∘ z)) (10 * d + 8) ∧
        ∃ b : Branch p n T.E (Duo K),
          b.Valid T.view W U (pull f X) (pull f Y) ∧
          b.out (d+1) = Function.swap (Prod.fst ∘ z) ∧ BranchNarrow b (target p) ∧
          DisplaysBranch (x ∘ f) z b) := by
  have h := tk.fan (ExactSites.upward B)
    (by rw [ExactSites.upward_spec tk.scale, Cell.hull_insert, sup_comm]; rfl)
    hY wY (by omega)
  let a := fun e => (Pass.entries Fan.PulseCode.vector (x e),
    Fan.PulseCode.vector (Function.swap Y e))
  let budget := (Fintype.card p.Bin : ℝ) * Fintype.card p.Bin * fanFee p n
  refine (h.read Prod.snd (c:=a) (fun _ => rfl)).follow
    (q:=Fan.PulseCode.sweep B p.count n) (mid:=Pass.entries (Pass.entries Fan.PulseCode.vector))
    (δ:=budget) (fun v y => Fan.PulseCode.product B v.1 y)
    (Fan.PulseCode.assemble B (d+1)) (Fan.PulseCode.assemble B (d+1))
    (Fan.PulseCode.save B (d+1)) le_rfl ?_
  intro T f y hy
  have hy₀ := hy T (.id T)
  have hx₀ := hx.later f
  let usePair (ij : p.Bin × p.Bin) := ExactSites.admit B ij = true
  let input (ij : p.Bin × p.Bin) :=
    if usePair ij then packet (x ∘ f) ij.1 * packet y ij.2 else 0
  let toll (ij : p.Bin × p.Bin) := if usePair ij then fanFee p n else 0
  let post (ij : p.Bin × p.Bin) (R : State) (g : Hom T R) (z : R.E → p.Bin → Vec K n) :=
    Packets W R p.Kcom (pull g (input ij)) (10*d + 4 + 1) z
  let c := fun e => Fan.PulseCode.product B (a (f e)).1 (Pass.entries Fan.PulseCode.vector (y e))
  have eq (ij : p.Bin × p.Bin) (e : T.E) : c e ij =
      Fan.PulseCode.vector (Function.swap (input ij) e) := by
    rw [show c e ij = Fan.PulseCode.vector (Fan.PulseCode.product B (x (f e)) (y e) ij) from
      Fan.PulseCode.vector_product B (x (f e)) (y e) ij]
    unfold Fan.PulseCode.product input usePair
    split <;> rfl
  have build (ij : p.Bin × p.Bin) (R : State) (g : Hom T R) :
      Pass.Exec (Fan.PulseCode.work B n ij) (S:=R) (fun e => c (g e) ij)
        (Pass.entries Fan.PulseCode.vector) (toll ij) (fun U a => post ij U (g.trans a)) := by
    by_cases h : usePair ij
    · have h' : ExactSites.admit B ij = true := h
      have ei : (fun e => c (g e) ij) = fun e =>
          Fan.PulseCode.vector (Function.swap (input ij) (g e)) := funext fun _ => eq _ _
      rw [ei]
      simp only [Fan.PulseCode.work,toll,post,input,ite_eq_left h,ite_eq_left h']
      have held := ((hx₀.held ij.1).mono (hU.trans le_sup_left)).mul
        ((hy₀.held ij.2).mono (p.Kcom_le_Kup.trans le_sup_left))
      have width := ((hx₀.width ij.1).mul (hy₀.width ij.2)).mono
        (show _ ≤ 10 * d + 4 by omega)
      exact tk.fan (S:=R) (x:=pull g (packet (x ∘ f) ij.1 * packet y ij.2)) (d:=10*d+4)
        (ExactSites.common B) (by rw [ExactSites.common_spec tk.scale]; rfl)
        (fun i => (held i).pull g.map) (fun i e => width i _) (by omega)
    · have h' : ¬ (ExactSites.admit B ij = true) := h
      simp only [Fan.PulseCode.work,toll,post,input,ite_eq_right h,ite_eq_right h']
      refine Pass.single_ok (fun _ => 0) (fun _ => 0) (fun _ => Fan.PulseCode.sector_zero.symm) le_rfl ?_
      intro U a
      refine ⟨?_, fun _ => Held.zero, fun _ _ _ => ⟨WidthLE.zero, WidthLE.zero⟩⟩
      change (∑ _ : p.Bin, (0 : Sig n U.E (Duo K))) = 0
      simp
  have all : Pass.Exec (Fan.PulseCode.sweep B p.count n) (S:=T) c
      (Pass.entries (Pass.entries Fan.PulseCode.vector)) (∑ ij : p.Bin × p.Bin, toll ij)
      (fun V g (z : V.E → p.Bin × p.Bin → p.Bin → Vec K n) =>
        ∀ ij, post ij V g (fun e => z e ij)) :=
    Pass.ordered_ok (S:=T) (ι:=p.Bin × p.Bin) (ExactSites.pairs p.count) (Fan.PulseCode.work B n) c
      (Pass.entries Fan.PulseCode.vector) Fan.PulseCode.sector_zero toll post build
  refine (all.mono ?_).weaken ?_
  · have hf : 0 ≤ fanFee p n := by
      have := p.W_pos
      unfold fanFee
      positivity
    refine le_trans (Finset.sum_le_sum (g := fun _ => fanFee p n)
      (fun ij _ => show toll ij ≤ fanFee p n from ?_)) ?_
    · unfold toll
      split
      · exact le_rfl
      · exact hf
    · simp [budget]
  intro T' g z hz
  have hx' := hx.later (f.trans g)
  have hy' := hy T' g
  let b : Branch p n T'.E (Duo K) :=
    ⟨packet (x ∘ (f.trans g)), packet (y ∘ g),
      fun i j => packet (fun e => z e (i, j))⟩
  have v : b.Valid T'.view W U (pull (f.trans g) X) (pull (f.trans g) Y) :=
    ⟨hx'.total, hy'.total, fun i j hi hj => by
      have hsum := (hz (i,j)).total
      rw [show input (i,j) = packet (x ∘ f) i * packet y j from ite_eq_left (show usePair (i,j) from
        (ExactSites.admit_iff eB i j).mpr ⟨hi,hj⟩)] at hsum
      exact hsum,
      hx'.held, hy'.held, fun i j => (hz (i, j)).held⟩
  have out : b.out (d + 1) = Function.swap
      (fun e => ExactSites.packets B (d+1) (z e)) := by
    funext k e
    have fold := ExactSites.packets_eq eB (d:=d+1) (by omega) hd (z e)
    simp [b, Branch.out, packet, Function.swap, fold]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Finset.sum_apply k (retained (d+1) i j) (z e (i,j))).symm
  refine ⟨?_, b, v, out, ⟨?_, ?_⟩, ?_⟩
  · change Width p (Function.swap (fun e => ExactSites.packets B (d+1) (z e))) _
    rw [← out, Branch.out]
    exact tk.room.sum fun i => tk.room.sum fun j => tk.room.sum (hz (i, j)).width
  · exact fun i => ((hx'.width i).mono (by omega)).finish
  · exact fun j => ((hy'.width j).mono (by omega)).finish
  · exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

/-- Setup seen in an extension. -/
def later (s : Setup p S.view n (Duo K)) (f : Hom S T) : Setup p T.view n (Duo K) :=
  ⟨s.walls, s.ctrl ∘ f, pull f s.Y, s.hctrl.pull f.map, fun i => (s.hY i).pull f.map⟩

/-- The moving pair and two fixed tables of left factors. -/
abbrev Stage (p : Params q) (K : Type) [Field K] (n : ℕ) :=
  Fan.PulseCode.Frame p.count n (Duo K)

def anchor (av : E → Stage p K n) : Sig n E (Duo K) := vec₁ (Prod.fst ∘ av)
def moving (av : E → Stage p K n) : Sig n E (Duo K) := vec₂ (Prod.fst ∘ av)

def Prepared (s : Setup p S.view n (Duo K)) (av : S.E → Stage p K n) : Prop :=
  Packets s.walls S p.Kin s.Y 3 (fun e => (av e).2.1) ∧
  Packets s.walls S p.Kdown (anchor (p := p) av) 3 (fun e => (av e).2.2)

/-- d gap operations, two initial fan operations and d-1 pairs of branches. -/
def prefixCost (p : Params q) (n d : ℕ) : ℝ :=
  d * fee p n + 2 * fanFee p n + ((d : ℝ) - 1) * (2 * rightCost p n)

open Fan.PulseCode (Finish)

def beginAt (s : Setup p S.view n (Duo K)) (e : S.E) : Fan.PulseCode.Start n Fan.PulseCode.Pairs :=
  (s.ctrl e,Fan.PulseCode.vector (Function.swap s.Y e))

def produced (s : Setup p S.view n (Duo K)) (v : S.E → Finish p.count n (Duo K)) :
    Sig n S.E (Duo K) := Function.swap fun e => Fan.PulseCode.difference (s.ctrl e) (v e)

def seen (v : E → Finish p.count n (Duo K)) (b : Fork p n E (Duo K)) : Prop :=
  DisplaysBranch (fun e => (v e).1.2.1) (fun e => (v e).2.1) b.fst ∧
  DisplaysBranch (fun e => (v e).1.2.2) (fun e => (v e).2.2) b.snd

def CanRun (B : ℕ) (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Pass.Exec (Fan.PulseCode.run B p.count n d) (S:=S) (beginAt s) Fan.PulseCode.frame
    (prefixCost p n d) (fun T f (av : T.E → Stage p K n) =>
      Prepared (later s f) av ∧ Width p (moving (p := p) av) (10 * d) ∧
        ∃ u, Run (later s f) u (anchor (p := p) av) d (moving (p := p) av))

def CanEnd (B : ℕ) (s : Setup p S.view n (Duo K)) (d : ℕ) : Prop :=
  Pass.Exec (Fan.PulseCode.final B p.count n d) (S:=S) (beginAt s) Fan.PulseCode.finish
    (prefixCost p n d + 2 * rightCost p n) (fun T f ar =>
      Prepared (later s f) (Prod.fst ∘ ar) ∧ Width p (produced (later s f) ar) (10 * d + 9) ∧
      ∃ (u v : Sig n T.E (Duo K)) (b : Fork p n T.E (Duo K)),
        Run (later s f) u (anchor (p := p) (Prod.fst ∘ ar)) d v ∧
        b.Valid (later s f) (anchor (p := p) (Prod.fst ∘ ar)) v ∧
        b.raw (later s f).ctrl (d + 1) = produced (later s f) ar ∧
        BranchNarrow b.fst (target p) ∧ BranchNarrow b.snd (target p) ∧ seen ar b)

namespace Toolkit
variable {s : Setup p S.view n (Duo K)}

theorem prepare (tk : Toolkit K s.walls B) (w : Width p s.Y 1) :
    CanRun B s 1 := by
  have hk := p.k_pos
  let first := (tk.gap s.held_b (w.scramble _) (by omega)).read
    (fun a : Fan.PulseCode.Start n Fan.PulseCode.Pairs => a.2 ∘ a.1.symm)
    (c:=beginAt s) (fun _ => rfl)
  let paired : Pass (Fan.PulseCode.Vector n × Fan.PulseCode.Vector n)
      (Sector p.count n Fan.PulseCode.Pairs × Sector p.count n Fan.PulseCode.Pairs) :=
    Pass.follow (Pass.read (Fan.PulseCode.packets B p.count (ExactSites.kin B) n) Prod.fst)
      (Fan.PulseCode.packets B p.count (ExactSites.downward B) n)
      (fun z _ => z.2) Prod.mk
  unfold CanRun
  refine first.follow (q:=paired) (mid:=Pass.double (Pass.entries Fan.PulseCode.vector))
    (Y:=(p.Bin → Vec K n) × (p.Bin → Vec K n)) (δ:=fanFee p n + fanFee p n)
    (fun a z => (a.2,z.2)) Fan.PulseCode.swapPair Fan.PulseCode.swapPair
    (fun _ _ => rfl) (le_of_eq (by unfold prefixCost; push_cast; ring)) ?_
  intro T f z hz
  let t := later s f
  have wy : Width p t.Y 1 := fun i e => w i (f e)
  have upper := tk.fan (ExactSites.kin B) (by rw [ExactSites.kin_spec tk.scale]; rfl)
    t.hY (wy.mono (show 1 ≤ 2 by decide)) (by omega)
  let source := fun e => ((beginAt s (f e)).2,(Pass.double Fan.PulseCode.vector (z e)).2)
  refine (upper.read Prod.fst (c:=source) (fun _ => rfl)).follow
    (q:=Fan.PulseCode.packets B p.count (ExactSites.downward B) n)
    (mid:=Pass.entries Fan.PulseCode.vector) (Y:=p.Bin → Vec K n) (δ:=fanFee p n)
    (fun a _ => a.2) Prod.mk Prod.mk (fun _ _ => rfl) le_rfl ?_
  intro M g y hy
  obtain ⟨hr, -, wa'⟩ := hz M g
  refine (tk.fan (ExactSites.downward B)
    (by rw [ExactSites.downward_spec tk.scale, Cell.hull_insert,sup_comm]; rfl)
    hr.held_down wa' (by omega)).weaken ?_
  intro U a b ha
  have hx := hy U a
  obtain ⟨hg', wu, -⟩ := hz U (g.trans a)
  exact ⟨⟨hx, ha⟩, wu.mono (by decide), _, .start hg'⟩

theorem advance (tk : Toolkit K s.walls B) (eB : (B:ℝ) = p.B)
    (ld : 1 ≤ d) (hd : d < p.k)
    (h : CanRun B s d) : CanEnd B s d := by
  unfold CanRun at h
  unfold CanEnd
  refine h.follow (q:=Pass.both (Fan.PulseCode.right B p.count n (d+1)))
    (Y:=Side p.count n (Duo K) × Side p.count n (Duo K))
    (mid:=Pass.double Fan.PulseCode.printed) (δ:=2 * rightCost p n)
    (fun a z => Fan.PulseCode.feed a.1 z) Prod.mk Prod.mk (fun _ _ => rfl) le_rfl ?_
  intro T f av hav
  obtain ⟨⟨wY, -⟩, wv, _, hr⟩ := hav T (.id T)
  let t := later s f
  have hc : T.center.HoldsOn p.Kup t.ctrl⁻¹ :=
    fun z hz => t.hctrl_inv z (p.Kup_le_S hz)
  have first := tk.with_left eB ld hd p.Kcom_le_Kin wY (hr.held.scramble hc) (wv.scramble _)
  let source := fun e => Fan.PulseCode.feed (s.ctrl (f e)) (Fan.PulseCode.frame (av e))
  rw [two_mul]
  refine (first.read Prod.fst (c:=source) (fun _ => rfl)).follow
    (q:=Fan.PulseCode.right B p.count n (d+1)) (mid:=Fan.PulseCode.printed)
    (Y:=Side p.count n (Duo K)) (δ:=rightCost p n)
    (fun a _ => a.2) Prod.mk Prod.mk (fun _ _ => rfl) le_rfl ?_
  intro M g y hy
  obtain ⟨⟨-, wa'⟩, wv', _, hr'⟩ := hav M g
  refine (tk.with_left eB ld hd p.Kcom_le_Kdown wa' hr'.held wv').weaken ?_
  rintro U a z ⟨w₂,b₂,h₂,e₂,n₂,y₂⟩
  obtain ⟨w₁,b₁,h₁,e₁,n₁,y₁⟩ := hy U a
  obtain ⟨prepared, -, u, hr'⟩ := hav U (g.trans a)
  let π := (later s (f.trans (g.trans a))).ctrl
  refine ⟨prepared, (w₁.scramble π).sub w₂ tk.room, u, _, ⟨b₁,b₂⟩, hr', ⟨h₁,h₂⟩,
    ?_, n₁,n₂, y₁,y₂⟩
  change scramble π (b₁.out _) - b₂.out _ = _
  rw [e₁, e₂]
  rfl

theorem next_gap (tk : Toolkit K s.walls B) (ld : 1 ≤ d) (hd : d < p.k)
    (h : CanEnd B s d) : CanRun B s (d + 1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  unfold CanRun
  unfold CanEnd at h
  refine h.follow (q:=Fan.PulseCode.gap B n) (Y:=Vec K n × Vec K n)
    (mid:=Pass.double Fan.PulseCode.vector) (δ:=fee p n)
    (fun a w => Fan.PulseCode.difference a.1 w)
    Fan.PulseCode.replace Fan.PulseCode.replace (fun _ _ => rfl)
    (le_of_eq (by unfold prefixCost; push_cast; ring)) ?_
  intro T f ar har
  obtain ⟨-, wr, _, _, _, -, hb, e, -⟩ := har T (.id T)
  have held : Held T.view p.Kcom (produced (later s f) ar) := e ▸ hb.held_raw (d+1+1)
  simp only [beginAt,Fan.PulseCode.difference_ok]
  refine (tk.gap held wr (by omega)).weaken ?_
  rintro U g z ⟨hz, w, -⟩
  obtain ⟨prepared, -, u, v, b, hr, hb', e', -⟩ := har U g
  refine ⟨prepared, w.mono (by omega), u, .step (a' := vec₂ z) hr hb' ?_⟩
  rw [e']
  exact hz

theorem iterate (tk : Toolkit K s.walls B) (eB : (B:ℝ) = p.B)
    (w : Width p s.Y 1) (ld : 1 ≤ d) (hd : d ≤ p.k) :
    CanRun B s d := by
  induction d, ld using Nat.le_induction with
  | base => exact tk.prepare w
  | succ d ld ih => exact tk.next_gap ld hd (tk.advance eB ld hd (ih (by omega)))

end Toolkit

theorem output_cost (hd : 1 ≤ d) :
    prefixCost p n d + 2 * rightCost p n ≤ ((d + 1 : ℕ) : ℝ) * (3 * fee p n) := by
  have h : rightCost p n + fanFee p n ≤ fee p n := by
    unfold rightCost
    linarith only [fee_branch p n]
  have hfan : 0 ≤ fanFee p n := by
    have hW := div_nonneg (zero_le_one (α := ℝ)) p.W_pos.le
    exact mul_nonneg (Nat.cast_nonneg n) (add_nonneg hW hW)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold prefixCost
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d),
    mul_nonneg (sub_nonneg.mpr hd') hfan, fee_nonneg p n]

end Build

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
