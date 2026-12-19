module
public import RH.Coefficients.Local.KKernel
public import RH.Coefficients.Grading.SectorFamilyDiagonal
import RH.Prices.Views.Pure
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
variable {L X I Y J B : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
include hv
theorem contract_window [AddCommMonoid B]
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (window : Deg Y J → Finset B)
    (hsum : ∀ l e, b.coeff l e = ∑ i ∈ window e,
      a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
    (hzero : ∀ l e i, i ∉ window e → a.coeff l (r.symm (e, i)) * u (r.symm (e, i)) = 0)
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    F.graded b ≤ F.graded a := by
  classical
  -- First pay for and insert the scalar multiplier.
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : F.graded a' ≤ F.graded a := by
    rw [← add_zero (F.graded a), ← Panel.value_zero (G:=G)]
    refine F.diagonal hv a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  -- Now apply the indicator kernel.
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  -- The indicator does not inspect membership in the window.
  -- The weighted coefficients, rather than the indicator, vanish outside it.
  let f (e : Deg Y J) (i : B) := r.symm (e, i)
  let D (e) := (window e).image (f e)
  have hi (e) : Function.Injective (f e) := fun _ _ h =>
    (Prod.mk.inj (r.symm.injective h)).2
  have hs (l) (e) : Function.support (fun d => a'.coeff l d * φ (U l d e)) ⊆
      (D e : Set (Deg X I)) := by
    intro d hd
    have hd' : a'.coeff l d * φ (U l d e) ≠ 0 := hd
    by_cases he : (r d).1 = e
    · have hd0 : a.coeff l d * u d ≠ 0 := left_ne_zero_of_mul hd'
      have hmem : (r d).2 ∈ window e := by
        by_contra hnot
        apply hd0
        simpa [← he] using hzero l e (r d).2 hnot
      exact Finset.mem_image.mpr ⟨(r d).2,hmem,by simp [f,← he]⟩
    · exact False.elim (hd' (by simp [U,he]))
  have hf (l) (e) := (Finset.finite_toSet (D e)).subset (hs l e)
  rw [← add_zero (F.graded a'), ← Panel.value_zero (G:=G)]
  refine F.kernel hv a' b φ (fun _ => hv.apply_natCast_le_one (by simp) (by simp))
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (hs l e)]
    unfold D
    rw [Finset.sum_image (hi e).injOn, hsum]
    exact Finset.sum_congr rfl fun i _ => by simp [a',f,U]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
