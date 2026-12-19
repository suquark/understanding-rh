module
public import RH.Prices.Program.FusionLocal

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

/-- The radius is computed directly from the rational coordinate table. -/
def RationalSites.radius {I : Type} [Fintype I] (a : I → Fin 2 → ℚ) : ℕ :=
  ⌈∑ i, ∑ j, |a i j|⌉₊

noncomputable section

/-- Only the coordinates of positions need to be rational.
Distances, widths and price values may still be irrational. -/
def RationalSites (S : Finset Plane) : Prop :=
  ∀ x ∈ S, ∀ i : Fin 2, ∃ q : ℚ, x i = (q:ℝ)

namespace RationalSites
variable {S A : Finset Plane}

lemma shifted (sites : RationalSites S) (boxes : RationalSites A) :
    RationalSites ((A.product S).image fun t => t.2 + t.1) := by
  intro p hp i
  obtain ⟨⟨a,x⟩,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨ha,hx⟩ := Finset.mem_product.mp ha
  obtain ⟨q,hq⟩ := sites x hx i
  obtain ⟨r,hr⟩ := boxes a ha i
  exact ⟨q+r,by change x i + a i = _; rw [Rat.cast_add,hq,hr]⟩

lemma insert_zero (sites : RationalSites S) : RationalSites (insert 0 S) := by
  intro p hp i
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact ⟨0,by simp⟩
  exact sites p h i

lemma coordinates (sites : RationalSites S) :
    ∃ a : S → Fin 2 → ℚ, ∀ y : S, ∀ i, y.val i = (a y i:ℝ) := by
  choose a h using fun (y : S) (i : Fin 2) => sites y.val y.property i
  exact ⟨a,h⟩

end RationalSites

namespace RationalSites
variable {S : Finset Plane}

theorem radius_spec {I : Type} [Fintype I] (a : I → Fin 2 → ℚ)
    (u : I → Plane) (read : ∀ y i, u y i = (a y i:ℝ)) :
    ∑ i, ‖u i‖ ≤ (radius a:ℝ) := by
  have le (j : I) : ‖u j‖ ≤ (↑(∑ k, |a j k|:ℚ):ℝ) := by
    have eq : ‖u j‖ ^ 2 = (a j 0:ℝ)^2 + (a j 1:ℝ)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,read,read]
    simp only [Fin.sum_univ_two,Rat.cast_add,Rat.cast_abs]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (a j 0:ℝ),sq_abs (a j 1:ℝ),
      mul_nonneg (abs_nonneg (a j 0:ℝ)) (abs_nonneg (a j 1:ℝ))]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => le i).trans ?_
  rw [← Rat.cast_sum]
  exact_mod_cast Nat.le_ceil (∑ i, ∑ j, |a i j|)

end RationalSites
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
