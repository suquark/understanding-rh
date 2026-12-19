module
public import RH.Digits.Sharing.PairedSeq
import RH.Digits.Labels.Mask
import RH.Digits.Labels.Read
import RH.Digits.Comparison.Aperture
import RH.Digits.Labels.MaskConvexity
import RH.Digits.Labels.Baseline
import RH.Digits.Labels.ReadEquiv
import RH.Digits.Labels.CenteredPrice
import RH.Geometry.Width.Axis
import RH.Digits.Labels.Representation
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open PriceDescent.Window
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
variable {Ω : Type*} {μ : Filter Ω}
variable {K : Type} [Field K] (p : Ice μ K)
variable {E F G : Type} [Finite E] [Nonempty E] [Finite F] [Nonempty F]
variable [AddCommGroup G] [Finite G]
variable {ι : Type} [Finite ι] [Nonempty ι]

private def shiftPart (i : ι) (y w : E → G) (a : Shares ι y) : Shares ι w where
  base := a.base
  part j := a.part j - if j = i then (y-w) a.base else 0
  sum_part := by
    let := Fintype.ofFinite ι
    have e := a.sum_part
    rw [finsum_eq_sum_of_fintype] at e
    simp [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,e]

/-- Only the indicated share must change. The other sites receive nothing.
A single local copy of the difference permits the translation. -/
lemma shift_one (V : View Plane E) (y w : E → G) (t : ι → Finset Plane) (i₀ : ι)
    (C : View Plane (Shares ι y)) (read : V.read y t ≤ C)
    (copy : View.copies (t i₀) ((y-w) ∘ Shares.base) ≤ C) :
    ∀ᶠ a in μ, p.center (V.read w t) a ≤ p.center C a := by
  have sur : Function.Surjective (shiftPart i₀ y w) := by
    intro a
    refine ⟨shiftPart i₀ w y a, Shares.ext rfl (funext fun j => ?_)⟩
    simp only [shiftPart,Pi.sub_apply]
    split <;> abel
  have rel : (V.read w t).comap (shiftPart i₀ y w) ≤ C.center := by
    intro r a d e
    have k := read e.1
    refine ⟨k.1,fun hz => congrArg (fun a => (shiftPart i₀ y w a).part) (e.2 hz),?_⟩
    intro j hj
    change a.part j - (if j = i₀ then (y-w) a.base else 0) =
        d.part j - (if j = i₀ then (y-w) d.base else 0)
    rw [show a.part j = d.part j from k.2.2 j hj]
    by_cases h : j = i₀
    · rw [h] at hj
      rw [show (y-w) a.base = (y-w) d.base from copy e.1 hj]
    · simp [h]
  filter_upwards [p.center_comap (V.read w t) _ sur,p.center_mono rel] with a eq bound
  rwa [eq,p.center_same] at bound

variable (V : View Plane E) (W : View Plane F) (x : E → G) (y : F → G)

lemma maskCost_prod_snd_paired (s : ι → Finset Plane) :
    ∀ᶠ z in μ, p.maskCost (V.prod W) (fun a => y a.2) s z = p.maskCost W y s z := by
  filter_upwards [p.maskCost_comap (V.prod W) (fun a => y a.2) s _
      (Equiv.prodComm F E).surjective, p.maskCost_prod_fst W V y s] with z a b
  rw [← a,show (V.prod W).comap (Equiv.prodComm F E) = W.prod V from View.ext fun _ _ _ => and_comm]
  exact b

/-- The full and contracted reads use the same old table with one copy at
`τ • axis`. The copy is paid inside the contraction factor. -/
lemma carry_one_paired (t : ι → Finset Plane) (i₀ : ι) (hi₀ : t i₀ = {axis})
    {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    ∀ᶠ z in μ, p.maskCost W y (scaleSites t τ) z ≤
      τ * (p.maskCost (V.prod W) (fun a => x a.1 + y a.2) t z +
        τ * Real.log (Nat.card G)) := by
  let s := scaleSites t τ
  let U := V ⊔ View.copies (s i₀) x
  let r : E × F → G := fun a => x a.1 + y a.2
  have rearrange : (V.prod W) ⊔ View.copies (s i₀) (x ∘ Prod.fst) = U.prod W := by
    ext t a b
    exact ⟨fun ⟨⟨v,w⟩,k⟩ => ⟨⟨v,k⟩,w⟩,fun ⟨⟨v,k⟩,w⟩ => ⟨⟨v,w⟩,k⟩⟩
  have move := shift_one p (U.prod W) r (y ∘ Prod.snd) s i₀ ((U.prod W).read r s)
    le_rfl (by
      rw [show r - y ∘ Prod.snd = x ∘ Prod.fst from funext fun _ => add_sub_cancel_right ..]
      exact fun _ _ _ h ht => h.1.1.2 ht)
  filter_upwards [move,maskCost_prod_snd_paired p U W y s,
    p.contract_copy (p.freshCost_eq_value _) (V.prod W) r (x ∘ Prod.fst) t i₀ hτ hτ'] with z sub prod mix
  rw [hi₀,Cell.hull_singleton,Cell.width_seg,norm_axis,one_mul] at mix
  rw [← prod]
  have f : p.maskCost (U.prod W) (y ∘ Prod.snd) s z ≤ p.maskCost (U.prod W) r s z :=
    sub_le_sub (sub_le_sub sub le_rfl) le_rfl
  change p.maskCost ((V.prod W) ⊔ View.copies (s i₀) (x ∘ Prod.fst)) r s z ≤ _ at mix
  rw [rearrange] at mix
  exact f.trans mix

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
