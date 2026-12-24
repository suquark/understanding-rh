module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Split

public import RH.Coefficients.Bose.Bridge

/-!
# The face principle on taps

Weight row variables and taps with arbitrary signed numbers.
If all monomials of a tap polynomial have degree at least its tap weight,
the terms at equality form its face. Replacing each tap by this part
does not increase the pressure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

section Coefficients

variable {B K : Type} [CommSemiring K]

/-- A coefficient and its face value, at given height above the plane. -/
structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0

namespace OnFace

variable {h k : ℝ} {x y u v : K}

lemma add (hx : OnFace h x y) (hu : OnFace h u v) : OnFace h (x + u) (y + v) := by
  constructor
  · intro hs
    by_cases hx' : x = 0
    · exact hu.nonneg (by simpa [hx'] using hs)
    · exact hx.nonneg hx'
  · rw [hx.eqn, hu.eqn]
    split <;> simp

lemma sum {ι : Type} {s : Finset ι} {x y : ι → K}
    (hx : ∀ i ∈ s, OnFace h (x i) (y i)) : OnFace h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · intro hs
    obtain ⟨i, hi, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (hx i hi).nonneg hx'
  · rw [Finset.sum_congr rfl (fun i hi => (hx i hi).eqn)]
    split <;> simp

lemma mul (hx : OnFace h x y) (hu : OnFace k u v) :
    OnFace (h + k) (x * u) (y * v) := by
  rw [hx.eqn, hu.eqn]
  by_cases hx' : x = 0
  · constructor <;> simp [hx']
  by_cases hu' : u = 0
  · constructor <;> simp [hu']
  constructor
  · exact fun _ => add_nonneg (hx.nonneg hx') (hu.nonneg hu')
  · simp only [add_eq_zero_iff_of_nonneg (hx.nonneg hx') (hu.nonneg hu')]
    by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [hh, hk]

lemma weight_zero (hx : OnFace h x y) (hy : y ≠ 0) : h = 0 := by
  by_contra h
  exact hy (hx.eqn.trans (ite_eq_right h))

end OnFace

lemma OnFace.hot_product {D : Type} [Fintype D] {x y : D → K}
    {f : D → ℝ} (hp : ∀ i, OnFace (f i) (x i) (y i)) :
    OnFace (∑ i, f i) (∏ i, x i) (∏ i, y i) := by
  classical
  generalize (Finset.univ : Finset D) = s
  induction s using Finset.induction_on with
  | empty => constructor <;> simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hp i).mul ih


open MvPolynomial

/-- All coefficients are at or above a plane, with a specified face polynomial. -/
def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPolynomial B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (F.coeff d) (G.coeff d)

namespace IsFace

variable {w : B → ℝ} {c r : ℝ} {F G H U : MvPolynomial B K}

lemma homogeneous (h : ∀ d, F.coeff d ≠ 0 → Finsupp.weight w d = c) :
    IsFace w c F F := by
  intro d
  by_cases hd : F.coeff d = 0
  · constructor <;> simp [hd]
  · constructor <;> simp [h d hd]

lemma zero_lower (h : IsFace w c F G) (hr : r < c) : IsFace w r F 0 := by
  intro d
  by_cases hd : F.coeff d = 0
  · constructor <;> simp [hd]
  · have hs : 0 < Finsupp.weight w d - r :=
      sub_pos.mpr (hr.trans_le (sub_nonneg.mp ((h d).nonneg hd)))
    exact ⟨fun _ => hs.le, by simp [hs.ne']⟩

lemma const (w : B → ℝ) (x : K) : IsFace w 0 (C x) (C x) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_C] at hd
  split at hd
  · subst d
    rw [map_zero]
  · exact (hd rfl).elim

lemma one (w : B → ℝ) : IsFace (K := K) w 0 1 1 := by
  simpa using const w (1 : K)

lemma var (w : B → ℝ) (i : B) : IsFace (K := K) w (w i) (X i) (X i) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · subst d
    rw [Finsupp.weight_single, one_smul]
  · exact (hd rfl).elim

lemma add (h : IsFace w c F G) (h' : IsFace w c H U) : IsFace w c (F + H) (G + U) := by
  intro d
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (h d).add (h' d)

lemma sum {ι : Type} {s : Finset ι} {F G : ι → MvPolynomial B K}
    (h : ∀ i ∈ s, IsFace w c (F i) (G i)) : IsFace w c (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro d
  rw [coeff_sum,coeff_sum]
  exact OnFace.sum fun i hi => h i hi d

lemma mul (h : IsFace w c F G) (h' : IsFace w r H U) : IsFace w (c + r) (F * H) (G * U) := by
  classical
  intro d
  rw [coeff_mul, coeff_mul]
  refine OnFace.sum fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, map_add, add_sub_add_comm]
  exact (h _).mul (h' _)

lemma pow (h : IsFace w c F G) (n : ℕ) : IsFace w (n • c) (F ^ n) (G ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one _
  | succ _ ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h

lemma rename_zero {A : Type} {f : A → B} (hf : ∀ x, w (f x) = 0)
    (F : MvPolynomial A K) : IsFace w 0 (rename f F) (rename f F) := by
  apply homogeneous
  intro d hd
  obtain ⟨e,he,-⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← he, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [hf]

end IsFace

end Coefficients



end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
