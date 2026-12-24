module

public import RH.Tensor.Identities.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.GeomSum

/-! Finite rectangular bounds for a prescribed table. Adapted from the pinned
OpenAI Arch/Summable.lean. No infinite series of coefficients is formed. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real

open scoped Classical in
theorem group_le {A B : Type*} (f : A × B → ℝ) (g : A → ℝ)
    (hn : ∀ p, 0 ≤ f p) (h : ∀ i (s : Finset B), ∑ j ∈ s, f (i, j) ≤ g i)
    (s : Finset (A × B)) :
    ∑ p ∈ s, f p ≤ ∑ i ∈ s.image Prod.fst, g i := by
  classical
  calc
    _ ≤ ∑ p ∈ (s.image Prod.fst) ×ˢ (s.image Prod.snd), f p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hn p)
      exact fun p hp => Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    _ ≤ _ := by rw [Finset.sum_product]; exact Finset.sum_le_sum fun i _ => h i _

theorem box_product {I A B : Type*} [Fintype I] (f : I → B → ℝ)
    (hnn : ∀ i x, 0 ≤ f i x) (C : I → ℝ) (hf : ∀ i (u : Finset B), ∑ x ∈ u, f i x ≤ C i)
    {e : A → I → B} (he : Function.Injective e) (s : Finset A) :
    ∑ x ∈ s, ∏ i, f i (e x i) ≤ ∏ i, C i := by
  classical
  let t i := s.image fun x => e x i
  calc
    _ = ∑ g ∈ s.image e, ∏ i, f i (g i) := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ g ∈ Fintype.piFinset t, ∏ i, f i (g i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => hnn _ _)
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    _ = ∏ i, ∑ y ∈ t i, f i y := (Finset.prod_univ_sum t f).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun y _ => hnn i y)
      fun i _ => hf i _

private theorem finite_geometric {r : ℝ} (hr : 0 ≤ r) (small : r < 1) (s : Finset ℕ) :
    ∑ k ∈ s, r ^ k ≤ exp (-log (1-r)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range (s.sup id + 1), r ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
        (fun _ _ _ => pow_nonneg hr _)
    _ ≤ _ := by
      rw [exp_neg,exp_log (sub_pos.mpr small),← one_div,le_div_iff₀ (sub_pos.mpr small),
        geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hr _)

private theorem map_prod_le {I R : Type*} [CommRing R] (v : RingSeminorm R)
    (hv : v 1 ≤ 1) (s : Finset I) (t : I → R) :
    v (∏ i ∈ s, t i) ≤ ∏ i ∈ s, v (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (map_mul_le_mul v _ _).trans (mul_le_mul_of_nonneg_left ih (apply_nonneg v _))

variable {X I R : Type*} [Fintype X] [Fintype I] [CommRing R]

open scoped NNReal

/-- The exponential radius of a budget. -/
@[expose] noncomputable def radius (x : ℝ) : ℝ≥0 := ⟨exp x, exp_nonneg _⟩

private theorem partial_l1 (v : MulRingNorm R) (a : X → ℝ)
    (p : MvPolynomial X R) (s : Finset (X →₀ ℕ)) :
    ∑ d ∈ s, v (p.coeff d) * exp (∑ x, d x * a x) ≤ l1 v (radius ∘ a) p := by
  classical
  have rwgt (d : X →₀ ℕ) :
      radiusWeight (radius ∘ a) d = exp (∑ x, d x * a x) := by
    rw [radiusWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exp_sum]
    simp_rw [exp_nat_mul]
    rfl
  simp_rw [l1_apply, rwgt]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_left (s₁ := s) (s₂ := p.support))
    (fun _ _ _ => mul_nonneg (apply_nonneg v _) (exp_nonneg _))) ?_
  refine le_of_eq (Finset.sum_subset Finset.subset_union_right ?_).symm
  intro d _ hd
  have : p.coeff d = 0 := not_not.mp (mt mem_support_iff.mpr hd)
  rw [this, map_zero, zero_mul]

/-- Each power index has its own geometric ratio. The partial row sum
uses the actual polynomial raised to the indicated power. -/
theorem box_ratios
    (v : MulRingNorm R) (a : X → ℝ) (b r : I → ℝ)
    (t : I → MvPolynomial X R) (small : ∀ i, r i < 1)
    (ht : ∀ i (k : ℕ), l1 v (radius ∘ a) (t i ^ k) * exp (-b i) ^ k ≤ r i ^ k)
    (s : Finset ((X →₀ ℕ) × (I →₀ ℕ))) :
    ∑ d ∈ s, v ((∏ i, t i ^ d.2 i).coeff d.1) *
      exp (-((∑ i, d.2 i * b i) - ∑ x, d.1 x * a x)) ≤
    exp (∑ i, -log (1-r i)) := by
  classical
  let n := l1 v (radius ∘ a)
  let damp (k : I →₀ ℕ) := ∏ i, exp (-b i) ^ k i
  have positive (i : I) (k : ℕ) : 0 ≤ n (t i ^ k) * exp (-b i) ^ k :=
    mul_nonneg (apply_nonneg n _) (pow_nonneg (exp_nonneg _) _)
  have hr (i) : 0 ≤ r i := by simpa using (positive i 1).trans (ht i 1)
  have expr (k : I →₀ ℕ) (d : X →₀ ℕ) :
      exp (-((∑ i, k i * b i) - ∑ x, d x * a x)) =
        exp (∑ x, d x * a x) * damp k := by
    unfold damp
    rw [neg_sub, sub_eq_add_neg, exp_add, ← Finset.sum_neg_distrib]
    simp_rw [exp_sum, ← mul_neg, exp_nat_mul]
  have hdamp (k) : 0 ≤ damp k := Finset.prod_nonneg fun _ _ => pow_nonneg (exp_nonneg _) _
  let F (d : (X →₀ ℕ) × (I →₀ ℕ)) :=
    v ((∏ i, t i ^ d.2 i).coeff d.1) *
      exp (-((∑ i, d.2 i * b i) - ∑ x, d.1 x * a x))
  calc
    _ ≤ ∑ d ∈ s.image Prod.fst ×ˢ s.image Prod.snd, F d := by
      change ∑ d ∈ s, F d ≤ _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hd => Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hd, Finset.mem_image_of_mem _ hd⟩)
        (fun _ _ _ => mul_nonneg (apply_nonneg v _) (exp_nonneg _))
    _ ≤ ∑ k ∈ s.image Prod.snd, ∏ i, r i ^ k i := by
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [F, expr, ← mul_assoc, ← Finset.sum_mul]
      refine le_trans ?_ (Finset.prod_le_prod₀
        (fun i _ => positive i (k i)) (fun i _ => ht i (k i)))
      rw [Finset.prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right
        ((partial_l1 v a _ _).trans
          (map_prod_le n (by simp [n]) _ (fun i => t i ^ k i))) (hdamp k)
    _ ≤ _ := by
      rw [exp_sum]
      exact box_product (fun i k => r i ^ k) (fun i _ => pow_nonneg (hr i) _)
        (fun i => exp (-log (1-r i))) (fun i => finite_geometric (hr i) (small i))
        (e := fun k : I →₀ ℕ => fun i => k i) DFunLike.coe_injective _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
