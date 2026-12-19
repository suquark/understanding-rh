module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Span
import Mathlib.Data.Nat.Log
public import RH.Prices.Height.FiniteGeneration

/-!
# A two-power certificate for changing an alphabet of tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Multiplicative

set_option maxHeartbeats 90000

abbrev GradedTensor (K S : Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ

variable {K S : Type} [Field K] {I : Type*}

abbrev issue (n : ℕ) (x : Obj K S) (j : ℤ) : GradedTensor K S :=
  ((ofAdd n, x), ofAdd j)

variable [NumberField K] [Rows K]
variable {a δ : ℝ}
/-- Each local expansion multiplies rows at one place throughout.
The table has one column for each place. -/
def issues (D : LocalIndex K → Finset (GradedTensor K S)) (n : ℕ) : WeightTest K S :=
  fun t x j => issue n x j ∈ Submonoid.closure (D t : Set (GradedTensor K S))

def Cashable (a δ : ℝ)
    (t : Multiplicative ℕ × Obj K S) (s : LocalIndex K → Finset (GradedTensor K S)) (c : ℕ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a + (n*δ+c)) (n*δ+c) (issues s n)

namespace Cashable
variable {x y : Multiplicative ℕ × Obj K S} {D E : LocalIndex K → Finset (GradedTensor K S)} {d e : ℕ}

lemma relax (h : Cashable a δ x D d) (le : d ≤ e) : Cashable a δ x D e := by
  unfold Cashable at *
  exact h.mono (by gcongr) (by gcongr) (fun _ _ _ p => p)

lemma one : Cashable a δ 1 D 0 := by
  simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,zero_mul,add_zero]
  exact HasSpanBound.one (fun _ => Submonoid.one_mem _)

lemma mul (h : Cashable a δ x D d) (k : Cashable a δ y D e) : Cashable a δ (x*y) D (d+e) := by
  simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add, add_mul] at *
  rw [add_add_add_comm (_*δ), add_add_add_comm (_*a)]
  exact h.mul k (fun _ _ _ _ _ p q _ => Submonoid.mul_mem _ p q)

lemma pow (h : Cashable a δ x D d) (r : ℕ) : Cashable a δ (x^r) D (r*d) := by
  induction r with
  | zero => rw [pow_zero,zero_mul]; exact one
  | succ r ih => rw [pow_succ,add_mul,one_mul]; exact ih.mul h

/-- Write a multiplicity as a number of full blocks and a remainder.
Only the remainder uses the single-copy allowance. -/
lemma copies {m : ℕ} (hm : 0 < m) (single : Cashable a δ x D d)
    (block : Cashable a δ (x^m) D 0) (r : ℕ) :
    Cashable a δ (x^r) D ((m-1)*d) := by
  rw [← Nat.mod_add_div r m, pow_add, pow_mul]
  refine ((single.pow _).mul (block.pow _)).relax ?_
  rw [mul_zero,add_zero]
  exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (Nat.mod_lt r hm))

end Cashable

set_option maxHeartbeats 150000

section
variable {Z : Alpha K S}

/-- For each target, record the block length and the single-copy allowance.
Every target uses the same table D. -/
def finiteBill (fin : Z.Finite) (D : LocalIndex K → Finset (GradedTensor K S)) (a δ : ℝ) (d : ℕ) :=
  let := fin.fintype
  ∃ m e : Z → ℕ, (∑ j, (m j-1)*e j) = d ∧ ∀ j : Z,
    let x := (ofAdd j.val.1,j.val.2)
    0 < m j ∧ Cashable a δ x D (e j) ∧ Cashable a δ (x^(m j)) D 0

theorem finiteBill.words {fin : Z.Finite} {D : LocalIndex K → Finset (GradedTensor K S)} {d : ℕ}
    (h : finiteBill fin D a δ d) (m : ℕ) (w : Obj K S) (hw : w ∈ Words Z m) :
    HasSpanBound w (m*a + (m*δ+d)) (m*δ+d) (issues D m) := by
  let := fin.fintype
  obtain ⟨p,e,eq,ok⟩ := h
  subst d
  obtain ⟨I,tI,len,row,_,mem,rfl,rfl⟩ := hw
  let key (i : I) : Z := ⟨(len i,row i),mem i⟩
  let q (j : Z) := (ofAdd j.val.1,j.val.2)
  let r (j : Z) := (Finset.univ.filter fun i => key i = j).card
  have eq : (ofAdd (∑ i, len i), ∏ i, row i) = ∏ j, (q j)^r j := by
    rw [ofAdd_sum, prod_mk_prod]
    change (∏ i, q (key i)) = _
    rw [← Finset.prod_fiberwise' _ key q]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_const _
  suffices Cashable a δ (ofAdd (∑ i,len i), ∏ i,row i) D (∑ j,(p j-1)*e j) from this
  rw [eq]
  generalize (Finset.univ : Finset Z) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact Cashable.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    obtain ⟨hp,single,block⟩ := ok j
    exact (single.copies hp block (r j)).mul ih

end

/-- Integer weights alone determine the count vectors. -/
def blocks (s : Finset (GradedTensor K S)) : Set (GradedTensor K S) :=
  let g (i : s) := toAdd i.val.2
  Blocks.library (fun i : s => i.val) g (max 1 (Finset.univ.sup (fun i => (g i).natAbs)))

def selected (D : Finset (GradedTensor K S)) : Alpha K S :=
  (fun z => (toAdd z.1.1,z.1.2)) '' (blocks D)

/-- Decompose separately at each place. The union is one common alphabet
for every shortness test and every subsequent purchase. -/
def available (D : LocalIndex K → Finset (GradedTensor K S)) : Alpha K S :=
  ⋃ t, selected (D t)

omit [NumberField K] [Rows K] in
/-- Multiplication preserves every verified submonoid condition on the
issued rows. Forgetting the grade retains a nonnegative-grade witness. -/
theorem selected.valid {D : Finset (GradedTensor K S)}
    {P : Submonoid (GradedTensor K S)} (ok : ∀ z ∈ D, z ∈ P)
    {n : ℕ} {x : Obj K S} (hx : (n,x) ∈ selected D) :
    ∃ j : ℤ, 0 ≤ j ∧ issue n x j ∈ P := by
  obtain ⟨z,⟨a,ha,rfl⟩,e⟩ := hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  let w : GradedTensor K S →* Multiplicative ℤ := MonoidHom.snd _ _
  refine ⟨toAdd (w (Blocks.eval (fun i : D => i.val) a)), ?_,
    Submonoid.prod_mem P (fun i _ => pow_mem (ok i.val i.property) _)⟩
  exact (Blocks.weighted w (fun i : D => i.val) a).symm ▸ ha.2.2.1

omit [NumberField K] [Rows K] in
/-- Nonnegative total grade suffices to split a product into selected
letters. This step uses only the lengths and grades of the finite rows. -/
theorem withdraw (D : Finset (GradedTensor K S))
    (zero : ∀ z ∈ D, toAdd z.1.1 = 0 → z.1.2 = 1)
    {n x j} (h : issue n x j ∈ Submonoid.closure (D : Set (GradedTensor K S))) (hj : 0 ≤ j) :
    x ∈ Words (selected D) n := by
  let w : GradedTensor K S →* Multiplicative ℤ := MonoidHom.snd _ _
  have trivial : ∀ z ∈ Submonoid.closure (D : Set (GradedTensor K S)),
      toAdd z.1.1 = 0 → z.1.2 = 1 := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z h => exact zero _ h
    | one => exact fun _ => rfl
    | mul z v _ _ a b =>
      intro e
      obtain ⟨l,r⟩ := Nat.add_eq_zero_iff.mp (show toAdd z.1.1 + toAdd v.1.1 = 0 from e)
      exact (congrArg₂ (· * ·) (a l) (b r)).trans (one_mul _)
  let s := D
  let g (i : s) := toAdd i.val.2
  let W := max 1 (Finset.univ.sup (fun i => (g i).natAbs))
  have hW (i) : |g i| ≤ (W:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun i => (g i).natAbs)
      (Finset.mem_univ i)).trans (le_max_right 1 _)
  have mem : issue n x j ∈ Submonoid.closure (blocks s) := by
    obtain ⟨a,_,ha⟩ := Submonoid.mem_closure_finset.mp h
    let m (i : s) := a i.val
    have eq : Blocks.eval (fun i : s => i.val) m = issue n x j :=
      (s.prod_attach (fun i => i ^ a i)).trans ha
    rw [← eq]
    exact Blocks.decompose _ g (le_max_left ..) hW m
      (by change 0 ≤ Blocks.bill (fun i : s => toAdd (w i.val)) m
          rw [← Blocks.weighted w (fun i : s => i.val) m, eq]; exact hj)
  suffices ∀ z ∈ Submonoid.closure (blocks s), z.1.2 ∈ Words (selected D) (toAdd z.1.1) from
    this _ mem
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem z hz =>
    rcases Nat.eq_zero_or_pos (toAdd z.1.1) with e | pos
    · obtain ⟨u,_,rfl⟩ := hz
      have inside : Blocks.eval (fun i : D => i.val) u ∈ Submonoid.closure (D : Set (GradedTensor K S)) :=
        Submonoid.prod_mem _ (fun i _ => pow_mem (Submonoid.subset_closure i.property) _)
      rw [trivial _ inside e,e]
      exact word_one
    exact word_single ⟨z,hz,rfl⟩ pos
  | one => exact word_one
  | mul _ _ _ _ f g => exact word_mul f g
/-- With d bits left over and q local indices, the test length
requires only a count and integer arithmetic. -/
def minimumLength (d q k : ℕ) : ℕ := (d + Nat.clog 2 q) * k + 1

private lemma enough_length (T : Type) [Fintype T] [Nonempty T] {d k n : ℕ}
    (hk : 0 < k) (hn : minimumLength d (Fintype.card T) k ≤ n) :
    (d:ℝ) + bits T < n * (1/(k:ℝ)) := by
  have bits_ceiling (U : Type) [Fintype U] [Nonempty U] :
      bits U ≤ ↑(Nat.clog 2 (Fintype.card U)) := by
    rw [bits_le_iff, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card U)
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ (by positivity : (0:ℝ) < k)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (le_refl (d:ℝ))
    (bits_ceiling T)) (Nat.cast_nonneg _)) ?_
  exact_mod_cast (show (d + Nat.clog 2 (Fintype.card T))*k < n from hn)

/-- Only two power records per generator enter the rule for changing tests.
The checker needs no weighted prices or a source of expansions at every power. -/
theorem finiteBill.redeem {Z : Alpha K S} {fin : Z.Finite} {k d : ℕ}
    {D : LocalIndex K → Finset (GradedTensor K S)} (bill : finiteBill fin D a (1/(k:ℝ)) d)
    (zero : ∀ t, ∀ z ∈ D t, toAdd z.1.1 = 0 → z.1.2 = 1)
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (hk : 0 < k) (he : 8 ≤ ε*k)
    (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∀ n : ℕ, minimumLength d (Fintype.card (LocalIndex K)) k ≤ n →
      DualBound (Words Z n) (c*n) (ε/2*n) (r.obj ^ n) →
      DualBound (Words (available D) n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 1 / (k:ℝ) ≤ ε/8 := (div_le_iff₀ (by positivity)).mpr (by linarith only [he])
  intro n hn
  have h2 := enough_length (LocalIndex K) hk hn
  have rate := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have step : HasSpanBound (Raw.of (r.lay.pow n) w).obj
      (n*a + (n*(1/(k:ℝ))+d)) (n*(1/(k:ℝ))+d) (issues D n) := bill.words n _ hw
  have g := step (r.lay.pow n) w rfl
  refine (g.exit (by positivity)
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun t y j hy _ hj =>
      words_mono (Set.subset_iUnion (fun k => selected (D k)) t)
        (withdraw (D t) (zero t) hy hj.le))).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, rate, bits_nonneg (LocalIndex K)]
  · linarith only [h2, rate, bits_nonneg (LocalIndex K)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
