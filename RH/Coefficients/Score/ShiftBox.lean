module
public import RH.Coefficients.Grading.SectorFamilyTransform
public import RH.Coefficients.Bose.Gates
import all RH.Coefficients.Sectors.Kernel
import RH.Prices.Views.Pure
import Mathlib.Tactic.Linarith

/-! One local operator per degree change. The branch is the increase of
the old tap degree. Reading it from both degree vectors lets us use the
original tap, with no extra coefficient weight and no duplicate tap. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter Graded Panel PriceDescent.Window
open scoped Classical
variable {K L X I R : Type} [Field K] [CommRing R] [Finite L] [Finite X] [Finite I]
    {Ω : Type*} {G : Filter Ω} {v : AbsoluteValue K ℝ}

def replace (a : Graded K L X I) (f : L → Deg X I → K) : Graded K L X I :=
  {a with coeff := f}

variable (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    (φ : R →+* K) (hint : ∀ x, v (φ x) ≤ 1)

include hv hint in
lemma branch (a : Graded K L X I) (f : L → Deg X I → K)
    (req : Deg X I → ℕ → Deg X I) (pick : Deg X I → Deg X I → ℕ)
    (mul : Deg X I → ℕ → R) (box : Deg X I → Finset ℕ)
    (hi : ∀ e q, pick (req e q) e = q)
    (hreq : a.degreeView.comap (fun z => req z.2 (pick z.1 z.2)) ≤
      a.degreeView.prod a.degreeView)
    (hm : (a.degreeView.prod a.degreeView).Pure (fun z => mul z.2 (pick z.1 z.2)))
    (bound : ∀ l e q, a.coeff l (req e q) * φ (mul e q) ≠ 0 → q ∈ box e)
    (sum : ∀ l e, f l e = ∑ q ∈ box e, a.coeff l (req e q) * φ (mul e q))
    (score : ∀ e q, q ∈ box e → a.score e ≤ a.score (req e q)) :
    F.graded (replace a f) ≤ F.graded a := by
  let u (_ : L) (d e : Deg X I) : R :=
    (if req e (pick d e) = d then 1 else 0) * mul e (pick d e)
  have nz (l d e) (h : a.coeff l d * φ (u l d e) ≠ 0) :
      req e (pick d e) = d ∧ pick d e ∈ box e := by
    have eq : req e (pick d e) = d := by
      by_contra no
      simp [u,no] at h
    refine ⟨eq, bound l _ _ ?_⟩
    simpa only [u,ite_true,one_mul,eq] using h
  have supp (l e) :
      Function.support (fun d => a.coeff l d * φ (u l d e)) ⊆
        ((box e).image (req e) : Set (Deg X I)) :=
    fun d h => Finset.mem_image.mpr ⟨_,(nz l d e h).2,(nz l d e h).1⟩
  rw [← add_zero (F.graded a),← Panel.value_zero]
  refine F.graded_transform hv
    (Graded.simple a (replace a f) φ hint u le_rfl ?_ ?_ ?_ ?_)
  · refine View.Pure.mul (View.pure_eq a.degreeView_separates ?_ ?_) ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
    · exact hm.pull (f := Prod.snd) (fun _ _ _ h => h.2)
  · intro l e
    exact (Finset.finite_toSet _).subset (supp l e)
  · intro l e
    change f l e = _
    have inj : Function.Injective (req e) := (show Function.LeftInverse (fun d => pick d e) (req e) from hi e).injective
    rw [finsum_eq_sum_of_support_subset _ (supp l e),
      Finset.sum_image inj.injOn, sum]
    exact Finset.sum_congr rfl fun q _ => by simp [u,hi]
  · intro l d e h
    obtain ⟨eq,mem⟩ := nz l d e h
    simpa only [replace,add_zero,eq] using score e _ mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
