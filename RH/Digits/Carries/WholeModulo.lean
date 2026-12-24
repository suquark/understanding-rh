import RH.Digits.Correction.BinaryRead
import RH.Geometry.Width.Axis

/-! Reading one of two summands from their sum modulo a prime power.
All reads remain available on later substitutions of the assignment set. -/

namespace UniformDigits.Whole
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter BinaryRead
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} {I : Type} {T : View Plane I}
    {U V E : I → ℤ} {m N : ℕ}

/-- The integer E at D need only agree with the sum in the finite ring. -/
theorem low_of_cover {q : ℕ} [Fact q.Prime] {J : Ice μ (ZMod q)} {A B : Cell} {d : Plane}
    (hU : Available J T A U) (hV : Available J T B V) (hE : Available J T (Cell.seg d) E)
    (eq : ∀ i, (U i + V i) % (q:ℤ)^m = E i % (q:ℤ)^m)
    (cover : ∀ P, (Cell.seg d).support P ≤ A.support P ∨ (Cell.seg d).support P ≤ B.support P) :
    Available J T (Cell.seg d) (fun i => U i % (q:ℤ)^m) := by
  let f := Int.castRingHom (ZMod (q^m))
  have sum : Available J T (Cell.seg d) ((f ∘ U)+(f ∘ V)) := by
    refine (hE.map f).congr ?_
    intro a
    change (E a : ZMod (q^m)) = (U a : ZMod (q^m)) + (V a : ZMod (q^m))
    rw [← Int.cast_add]
    apply ZMod.val_injective
    apply Nat.cast_injective (R:=ℤ)
    rw [ZMod.val_intCast,ZMod.val_intCast,Nat.cast_pow]
    exact (eq a).symm
  have endpt : d ∈ A ⊔ B := by
    apply Cell.seg_le.mp
    rw [←Cell.support_le_support,Cell.support_sup]
    exact fun P => le_max_iff.mpr (cover P)
  have hit := Available.split_pair (hU.map f) (hV.map f) sum endpt
  refine (hit.map (fun a => (a.val : ℤ))).congr ?_
  intro a
  change ((U a : ZMod (q^m)).val : ℤ) = _
  rw [ZMod.val_intCast,Nat.cast_pow]

/-- At every direction the midpoint reaches no farther than one endpoint. -/
theorem cover_axis (N : ℕ) (P : Plane) :
    (Cell.seg axis).support P ≤ (Cell.seg !₂[1,-(N:ℝ)]).support P ∨
    (Cell.seg axis).support P ≤ (Cell.seg !₂[1,(N:ℝ)]).support P := by
  simp only [Cell.support_seg]
  have h : ⟪!₂[1,-(N:ℝ)],P⟫ + ⟪!₂[1,(N:ℝ)],P⟫ = 2 * ⟪axis,P⟫ := by
    simp [axis,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    ring
  rcases le_total ⟪axis,P⟫ ⟪!₂[1,-(N:ℝ)],P⟫ with l | r
  · exact Or.inl (max_le_max_right _ l)
  · exact Or.inr (max_le_max_right _ (by linarith only [h,r]))

theorem low {J : Ice μ (ZMod 2)}
    (hU : T.center.Holds !₂[1,-(N:ℝ)] U) (hV : T.center.Holds !₂[1,(N:ℝ)] V)
    (hE : Available J T (Cell.seg axis) E)
    (eq : ∀ i, (U i + V i) % 2^m = E i % 2^m) :
    Available J T (Cell.seg axis) (fun i => V i % 2^m) := by
  have eq' : ∀ i, (V i + U i) % ((2:ℕ):ℤ)^m = E i % ((2:ℕ):ℤ)^m := by
    intro i
    simpa only [Nat.cast_ofNat, add_comm (V i)] using eq i
  simpa only [Nat.cast_ofNat] using
    low_of_cover (BinaryRead.readPoint J T hV) (BinaryRead.readPoint J T hU)
      hE eq' (fun P => (cover_axis N P).symm)

end
end UniformDigits.Whole
