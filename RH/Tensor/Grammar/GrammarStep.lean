module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Final

public import RH.Tensor.Separation.SeparatorConstruction

public import RH.Tensor.Grammar.GrammarExpand
public import RH.Tensor.Planar.PatchFinish

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify explicit integer
bounds, and assemble the compressor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

/-- The fiber of new configurations over an old tuple. -/
abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) :=
  (i : I) → {u // (A i).back u = c i}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

/-- Parts across all slabs. -/
abbrev Parts := (i : I) × (P i).I

abbrev desc (s : Parts P) := (P s.1).d s.2

abbrev J (s : Parts P) := (A s.1).J (desc P s)

abbrev Choices := ∀ s, J A P s

abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

/-- The new tuple from choices. -/
abbrev nextTuple (z : Choices A P) (i : I) :=
  (A i).expand (P i) (fun s => z ⟨i,s⟩)

abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

theorem parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)

theorem sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q

theorem sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms

theorem sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost

theorem arity : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)

/-- Numerical accuracy uses only the four-port bound, even before sparsity. -/
theorem data_count (hv : volume p.q c ≤ N) :
    Fintype.card (Data P w) ≤ 2^(4 * p.bits w * N) := by
  have ports (i : I) : ∑ j, ((P i).d j).k ≤ 4 * (c i).rows.card := by
    rw [← (P i).size, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => ((P i).d j).k_le
  rw [Fintype.card_pi]
  simp_rw [fun i => (P i).data_card (p.bits w)]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm 4,
    mul_assoc (p.bits w)]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  refine (Finset.sum_le_sum (fun i _ => ports i)).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ ((size_le_volume p.qpos c).trans hv)

theorem volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

theorem bill_next (z : Choices A P) :
    bill (nextTuple A P z) =
      ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ =>
    ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
      (Finset.sum_congr rfl fun _ _ => (h i).charge ..)

theorem accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Combined p.B p.C p.L (patchBits w) N (G.exponent j (bill c))
        (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h, p.accept_sum, sum_mass, sum_cost]

theorem weight_old :
    ∏ i, (L i).weight (c i) =
      ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

theorem weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple, fun i => (A i).weight (P i) (fun d t => ((h i).alt d t).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

include P in
/-- Numerical value over an entire fiber. -/
theorem fiber (hw : 0 < w)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4 * patchBits w * N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _
    (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
      ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h, weight_next P h]
  rw [← sum_cost P, weight_old P h]
  exact p.joint_value
    (J := J A P) (Y := Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2))
    hw (by rwa [sum_cost]) (by rwa [sum_mass])
    ((parts_le P).trans hv) (data_count P hv)
    (fun s => (h s.1).factor_count _) (fun _ s => (h s.1).factor_old ..)
    (fun _ s t => (h s.1).factor_alt ..) (fun _ s => (h s.1).exact_expansion ..)

theorem bound_next (hg : GateOK G S) (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨h0,hv,hclip⟩ := (accept_next P h z).mp ha
  rw [volume_next, bill_next P h, p.exponent_sum, sum_cost]
  exact p.joint_shrink
    (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k)
    (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans hv) (by rwa [sum_mass]) ((arity P).trans hv)
    (by rwa [sum_terms]) (hg.nonpos h0) hclip
    (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)

theorem descend (u : Fiber A c)
    (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  obtain ⟨ho,hv,-⟩ := (accept_next P h z).mp ha
  exact ⟨ho,hv⟩

theorem bounds (hg : GateOK G S) (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let P (i : I) := Classical.choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A P).surjective u
  exact bound_next P h hg hw ht z ha

theorem budgeted (hg : GateOK G S) (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a * N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr, ← bill_proj pr]
  intro ha
  let c i := (A i).back ((pr i).cfg (u i))
  obtain ⟨hv,he⟩ := bounds h hg hw ht (c := c)
    (fun i => ⟨(pr i).cfg (u i),rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (hv.trans hf) p.apos, le_trans (by omega) he⟩

omit h in
private theorem sum_near {X : Type} [Fintype X] {f g : X → ℝ}
    {n m k : ℕ} (B : Finset X) (hf : ∀ x, x ∉ B → f x = 0)
    (hg : ∀ x, x ∉ B → g x = 0)
    (hb : ∀ x ∈ B, Near (err n) (f x) (g x))
    (hc : B.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ x, f x) (∑ x, g x) := by
  rw [← Finset.sum_subset (B.subset_univ) (fun x _ => hf x),
    ← Finset.sum_subset (B.subset_univ) (fun x _ => hg x)]
  exact Near.sum_budget hb hc hm

theorem near {P : ℤ → Prop}
    (hw : 0 < w)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N P) :
    Near (err (2*N))
      (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq, Deck.bundle_eq, sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun c : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill c) ∧ volume p.q c ≤ N)
  have hB (c) : c ∈ B ↔ G.Accept j (bill c) ∧ volume p.q c ≤ N := by simp [B]
  refine sum_near (n := 4 * patchBits w * N) (k := 2*w*N) B ?_ ?_ ?_ ?_ ?_
  · intro c hc
    unfold CostGate.coeff
    split
    · rename_i ha
      have hz : ∏ i, (L i).weight (c i) = 0 := by
        by_contra hz
        exact hc ((hB c).mpr ⟨ha,hb.on_deck c ha hz⟩)
      rw [hz, Int.cast_zero, mul_zero]
    · rw [zero_mul]
  · intro c hc
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    · rename_i ha
      exact False.elim (hc ((hB c).mpr (descend h u ha)))
    · rw [zero_mul]
  · intro c hc
    obtain ⟨ha,hv⟩ := (hB c).mp hc
    exact fiber (fun i => Classical.choice (exhibit (c i))) h hw ha hv
  · exact Ready.count (fun i => (h i).ready) p.qpos p.kpos hw B
      (fun c hc => ((hB c).mp hc).2)
  · rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)

end Step

/-! ## The round schedule -/

namespace Params

variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)

def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)

def dim (r : ℕ) := 1 + 3*r

def terminals (z : ℕ) (s : Scale) := s.N * s.B z

def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Depth, buffer (lower bound on charge cap), overhead of certificates
are checked at worst parameter settings. -/
structure Sizes (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

/-- Only one patch width per actual round. -/
structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop extends p.Sizes m z t s e where
  patch (r : ℕ) : r < s.T → p.CanPatch (width t s r)

variable (m z t : ℕ) (s : Scale)

theorem width_mono : Monotone (width t s) := by
  intro x y h
  unfold width
  gcongr

theorem start_width (r) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)

theorem area_mono : Monotone (area m s) := by
  intro x y h
  unfold area
  gcongr

theorem cap_mono : Monotone (p.cap t s) := by
  intro x y h
  unfold cap
  gcongr
  omega

theorem dim_mono : Monotone dim := by intro x y h; unfold dim; omega

theorem quota_anti : Antitone (p.quota z s) := by
  intro x y h
  unfold quota
  gcongr
  exact p.apos

theorem quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos)
    (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))

theorem quota_step {r} (hr : r < s.T) :
    p.quota z s r = p.a * p.quota z s (r+1) := by
  rw [quota, quota, show s.T-r = s.T-(r+1)+1 by omega, pow_succ', mul_assoc]

theorem quota_end : p.quota z s s.T = s.N * s.B z * s.B 1 := by
  simp [quota, terminals]

namespace Plan

variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem quota_drop {r} (hr : r < s.T) :
    p.quota z s (r+1) < p.quota z s r := by
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [quota_step p z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (p.quota_pos z s (r+1))

theorem quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r) : 4*p.a*p.K * terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))

theorem basic_width (r) : 12*p.K ≤ width t s r :=
  π.basic.trans (start_width t s r)

theorem buffer_le_cap {r} (hr : r ≤ s.T) :
    p.buffer (width t s r) ≤ p.cap t s r := by
  have h : s.B (t+50) ≤ p.cap t s r := by
    simpa [cap] using p.cap_mono t s (Nat.zero_le r)
  refine le_trans ?_ (π.buffer.trans h)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ hr

theorem labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width _ _ _)))

theorem depth_ok {r} (hr : r ≤ s.T) :
    p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  refine le_trans ?_ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ hr
  · exact p.quota_anti _ _ (Nat.zero_le r)

end Plan

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Stage.finite

namespace Plan

variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)

theorem advance
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch r hr) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 3).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) u.ok hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)

theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    top := u.ok.top
    zero := u.ok.zero
    kit := u.U
    records x := (u.well x).card.trans (Nat.pow_le_pow_right (by decide) π.final_width)
    charge x r d := ((u.well x).charge r d).trans (by exact_mod_cast π.final_cap)
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compress
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

end Plan
/-! ## Bounds at one explicitly chosen scale -/

/-- At this scale, d records a bound on the exponent of the cost x. -/
def Cost (s : Scale) (d x : ℕ) : Prop := x ≤ 2^(s.T^d)

namespace Cost

variable {s : Scale} {d e x y : ℕ}

theorem const (hx : x ≤ s.T) : Cost s 1 x := by
  simpa [Cost] using hx.trans Nat.lt_two_pow_self.le

theorem B {i : ℕ} (h : i ≤ s.T) : Cost s 2 (s.B i) := by
  unfold Cost
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

set_option exponentiation.threshold 5000 in
private theorem budget (hx : Cost s d x) (hy : Cost s e y) :
    Cost s (d+e+1) (max (x+y) (x*y)) := by
  unfold Cost at *
  have hs : 2 ≤ s.T := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide : 0 < 10) : 1 ≤ horizon) s.horizon_lt_T
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x ≤ 2^m := hx.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y ≤ 2^m := hy.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem add (hx : Cost s d x) (hy : Cost s e y) : Cost s (d+e+1) (x+y) :=
  (le_max_left ..).trans (budget hx hy : max _ _ ≤ _)

theorem mul (hx : Cost s d x) (hy : Cost s e y) : Cost s (d+e+1) (x*y) :=
  (le_max_right ..).trans (budget hx hy : max _ _ ≤ _)

theorem pow_aux (hx : Cost s d x) (hy : y ≤ s.T^e) : Cost s (d+e) (x^y) := by
  unfold Cost at *
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hy)

theorem pow (hx : Cost s d x) (hy : y ≤ s.T) : Cost s (d+1) (x^y) :=
  hx.pow_aux (by simpa using hy)

set_option exponentiation.threshold 5000 in
theorem below (s : Scale) (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      (show 10^3 ≤ horizon by
        unfold horizon
        exact Nat.pow_le_pow_right (by decide) (by decide))))
    s.T_small

theorem close (hx : Cost s d x) (h : d ≤ 1000) : x ≤ 2^(s.B 1) :=
  le_trans hx (Nat.pow_le_pow_right (by decide) (below s h).le)

end Cost

theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl

theorem width_slack (C Z : ℕ) (h : Z+C ≤ s.B 1) :
    Z + C * width t s s.T ≤ s.B (t+14) := by
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

theorem initial_slack (h : m ≤ s.T) :
    s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _

/-- All constants needed before any patch or integer test is inspected. -/
def threshold (e : ℕ) : ℕ :=
  max 1000 (max m (max z (max (t+50) (max e (max (p.K+4) (max p.a (max (2*p.L)
    (max (4*p.a*p.K) (max (12*p.K) (p.K*p.q^p.K + p.B + (p.H+p.H)*2))))))))))

set_option exponentiation.threshold 1000 in
theorem sizes (e : ℕ) (ha : p.a = 2^(m+1)) (large : p.threshold m z t e ≤ s.T) :
    p.Sizes m z t s e := by
  simp only [threshold, max_le_iff] at large
  obtain ⟨h1000,hm,hz,ht,he,hK,ha',hL,hres,hbasic,hbuf⟩ := large
  have h1 : s.T ≤ s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self.le
  have ht' : t+13 ≤ s.T := by omega
  have dim_bound : dim s.T ≤ s.T^2 := by
    rw [pow_two]
    exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ (by omega))
  have h4 : 4 ≤ s.T := by omega
  have one := Cost.const (show 1 ≤ s.T from s.T_pos)
  have two := Cost.const (show 2 ≤ s.T by omega)
  have cap := ((Cost.const (show p.K+2 ≤ s.T by omega)).pow (le_refl s.T)).mul (Cost.B ht)
  have area := ((Cost.const (show 12 ≤ s.T by omega)).pow (le_refl s.T)).mul (Cost.B hm)
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (show p.K+1 ≤ s.T by omega)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert := (((area.add area).add two).pow h1000).mul ((area.add two).pow he)
  have label := profile.mul cert
  have hl := (((label.mul ((label.mul (Cost.const h4)).pow h4)).add two).pow
    (show p.K ≤ s.T by omega)).close (by decide)
  have x := (Cost.const hL).mul (two.mul (Cost.B ht'))
  have y := ((Cost.const ha').pow (le_refl s.T)).mul ((Cost.B hz).mul (Cost.B (show 1 ≤ s.T from s.T_pos)))
  have hdep := (x.mul y).close (by decide)
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres.trans h1,initial_slack m t s hm,hbasic.trans (h1.trans hb),?_,?_,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),
    dim_bound.trans (Cost.below s (by decide)).le,?_,cap.close (by decide)⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact (width_slack t s _ _ (hbuf.trans h1)).trans (s.B_mono (by omega))
  · have h' : 2^(s.B 1) ≤ s.N :=
      Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
    rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
    exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (hdep.trans h'))
  · rw [← zero_add ((p.K+1) * width t s s.T)]
    exact (width_slack t s (p.K+1) 0 ((show 0+(p.K+1) ≤ s.T by omega).trans h1)).trans
      (s.B_mono (by omega))

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def window (m : ℕ) : Grammar.Params :=
  ⟨2^(m+1), Separator.cutCap (12 * 2^(m+1)), Nat.pow_pos (by decide),
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)⟩

def needed (m : ℕ) : ℕ :=
  let K := Separator.cutCap (12 * 2^(m+1))
  let p := window m
  Patch.required K p.H

open Grammar.Params

/-- The table and separator constants are independent of the starting length. -/
def baseRounds (m : ℕ) :=
  let p := window m
  let e := Separator.labelExponent (12*2^(m+1))
  max (powerCap 1 horizon)
    (max (p.threshold m (peak+10^10) 100 e) (p.threshold m Recut.recutIndex 10000 e))

def chosen (m initial : ℕ) : Scale :=
  ⟨max (baseRounds m) (Nat.log 2 initial + 1), (le_max_left ..).trans (le_max_left ..)⟩

theorem one_window (m initial : ℕ) :
    let s := chosen m initial
    (∀ t, t = 100 ∨ t = 10000 → ∀ r, r < s.T →
        (window m).CanPatch (width t s r)) → TwoCuts m := by
  let p := window m
  let e := Separator.labelExponent (12*2^(m+1))
  let s := chosen m initial
  have both : max (p.threshold m (peak+10^10) 100 e)
      (p.threshold m Recut.recutIndex 10000 e) ≤ s.T :=
    (le_max_right _ _).trans (le_max_left (baseRounds m) _)
  obtain ⟨u,v⟩ := max_le_iff.mp both
  have sa := p.sizes m (peak+10^10) 100 s e rfl u
  have sb := p.sizes m Recut.recutIndex 10000 s e rfl v
  have sep := (Separator.log_scheme (12*2^(m+1))).2
  intro _ ready
  have a : p.Plan m (peak + 10^10) 100 s e := ⟨sa,ready 100 (.inl rfl)⟩
  have b : p.Plan m Recut.recutIndex 10000 s e := ⟨sb,ready 10000 (.inr rfl)⟩
  refine ⟨s,fun z small => ?_,fun S small => b.compress sep Recut.terminals_pos small⟩
  have hp : 0 < s.arity := (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)
  exact a.compress sep (fun _ : Unit => hp) (fun _ => small)

/-- The two cuts ask for counts of complete blocks. -/
def wireBlocks (m step : ℕ) (s : Scale) (t r : ℕ) :=
  Patch.Polygon.blocksAt (4*Separator.cutCap (12*2^(m+1))) step (Grammar.patchBits (width t s r))

def trialScale (m step start : ℕ) : Scale :=
  let K := Separator.cutCap (12 * 2^(m+1))
  chosen m (Patch.minWidth K step start)

theorem Patch.Ready.twoCuts (m step start : ℕ) (hp : 0 < step) :
    let s := trialScale m step start
    (∀ t, t = 100 ∨ t = 10000 → ∀ r, r < s.T →
        let a := wireBlocks m step s t r
        let D := branchDenom (4*Separator.cutCap (12 * 2^(m+1)))
        start ≤ a → Layer D (needed m) (D*step*a)) → TwoCuts m := by
  let K := Separator.cutCap (12 * 2^(m+1))
  let p := window m
  intro s cross
  have hs : Nat.log 2 (Patch.minWidth K step start) + 1 ≤ s.T := le_max_right (baseRounds m) _
  refine one_window m (Patch.minWidth K step start) fun t ht r hr => ?_
  have low : Patch.minWidth K step start ≤ s.B (t+1) := by
    refine le_trans ?_ (s.B_mono (show 1 ≤ t+1 by omega))
    rw [s.B_one]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans (Nat.pow_le_pow_right (by decide) hs)
  have hw : Patch.minWidth K step start ≤ Grammar.patchBits (width t s r) :=
    (low.trans (start_width t s r)).trans (Nat.le_mul_of_pos_left _ (by decide))
  intro V inst hV
  exact Patch.Ready.expand (K := K) (L := p.L) (H := p.H) hp hw
    (cross t ht r hr) p.window_size p.LH hV

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
