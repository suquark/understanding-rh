module
public import RH.Coefficients.Grading.SectorFamilyReadout
public import RH.Coefficients.Grading.SectorFamilyTransform
import all RH.Geometry.Reflection.Probes.Extraction
import RH.Prices.Views.Pure

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor
open Finset Graded Panel Bose
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v₀ : AbsoluteValue K ℝ} (P : Family G v₀ (id : Plane → Plane))
  (hv : IsNonarchimedean v₀)

include hv in
lemma local_extract {k : Type} [Field k] [Finite k]
    (φ : k →+* K) (small : ∀ x, v₀ (φ x) ≤ 1)
    {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L Y J)
    (z : L → k) (S : Finset k) (hS : ∀ l, z l ∈ S) (v : Plane)
    (r : Deg X I ≃+ Deg Y J × ℕ)
    (hl : b.label = a.label ⊔ View.copy v z)
    (hd : (b.degreeView.prod (View.atom v ℕ)).comap r ≤ a.degreeView)
    (hc : ∀ l d, a.coeff l d = b.coeff l (r d).1 * φ (z l) ^ (r d).2)
    {η : ℝ} (hs : ∀ d, (r d).2 < S.card → b.score (r d).1 ≤ a.score d + η) :
    P.graded b ≤ P.graded a + value G η := by
  classical
  obtain ⟨w, hw, hw_eval⟩ := image_vander S
  let U (d : Deg X I) e j := if (r d).1 = e then w j (r d).2 else 0
  have hn (d e j) (h0 : φ (U d e j) ≠ 0) : (r d).1 = e ∧ (r d).2 < S.card := by
    have h : U d e j ≠ 0 := by intro hh; apply h0; rw [hh, map_zero]
    rcases eq_or_ne (r d).1 e with h' | h'
    · dsimp only [U] at h
      rw [ite_eq_left h'] at h
      exact ⟨h', hw _ _ h⟩
    · exact (h (ite_eq_right h')).elim
  let ext (e : Deg Y J) (n : ℕ) := r.symm (e, n)
  have hinj (e) : Function.Injective (ext e) :=
    fun _ _ h => congrArg Prod.snd (r.symm.injective h)
  have hf (l e j) :
      Function.support (fun d => a.coeff l d * φ (U d e j)) ⊆
        (range (S.card)).image (ext e) := by
    intro d h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, r.symm_apply_apply d⟩
  -- The local transform.
  refine P.graded_transform hv (R:=k) (Q:=k) ⟨φ,small,id,a.label.center,fun _ _ _ h => h,v,z,?_,
      (fun _ => U),?_,fun l e j => ((range S.card).image (ext e)).finite_toSet.subset (hf l e j),?_,?_⟩
  · rw [hl]
    intro _ _ _ h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  · -- The copy/kernel index and the extra tap degree both live at `v`.
    let W := a.label.center.prod
      (a.degreeView.prod (b.degreeView.prod (View.atom v k)))
    have hp : W.Pure (fun x => if (r x.2.1).1 = x.2.2.1 then (1 : k) else 0) :=
      View.pure_eq b.degreeView_separates
        (fun _ _ _ h => (hd h.2.1).1) (fun _ _ _ h => h.2.2.1)
    have hh : W.Has v (fun x => w x.2.2.2 (r x.2.1).2) :=
      fun _ _ h => congrArg₂ w (h.2.2.2 rfl) ((hd h.2.1).2 rfl)
    refine (hp.mul hh.pure).congr fun x => ?_
    simp only [U, ite_mul, one_mul, zero_mul]
  · refine ⟨0, fun l e j => ⟨fun _ => le_rfl,?_⟩⟩
    rw [AddMonoidHom.zero_apply,ite_eq_left (show (0:ℝ)=0 from rfl)]
    symm
    rw [finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})
      (fun x hx => (hx (Subtype.ext x.property)).elim)]
    calc
      ∑ᶠ d, a.coeff l d * φ (U d e j)
          = b.coeff l e * φ (∑ n ∈ range (S.card), w j n * z l ^ n) := by
        rw [finsum_eq_sum_of_support_subset _ (hf l e j), sum_image (hinj e).injOn,
          map_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        have he : r (ext e n) = (e, n) := r.apply_symm_apply _
        dsimp only [U]
        rw [hc, he, ite_eq_left rfl, mul_assoc, map_mul, map_pow,
          mul_comm _ (φ (w j n))]
      _ = _ := by rw [hw_eval _ _ (hS l)]; split <;> simp
  · intro l d e j h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact hs d hlt

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
