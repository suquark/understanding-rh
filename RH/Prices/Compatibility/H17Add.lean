-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Compatibility.H17Action
public import RH.Prices.Rules.IResAPI

/-! First allow the cost of sharing a bit on the whole page. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s) {X Y : Type} [Finite X] [Finite Y]

lemma integral {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0)
    (rule : L.IRes (⊥ : Subring K) T M U) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket M U) ≤ a.P v (ticket L T) + δ := by
  let := Fintype.ofFinite X
  obtain ⟨k,hk,he⟩ := Layout.ires_iff.mp rule
  refine d.kernel Z v hT hU (hk.hom (⊥ : Subring K).subtype) ?_ he hd
  intro i
  obtain ⟨n,eq⟩ := Subring.mem_bot.mp (k i).property
  change v.val.reading (k i).val ≤ 1
  rw [← eq]
  exact v.val.int_le_one n

theorem add (L : Layout Plane X) {T U : X → K} (ht : T ≠ 0) (hu : U ≠ 0)
    (live : T+U ≠ 0) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket L (T+U)) ≤
      max (a.P v (ticket L T)) (a.P v (ticket L U)) + (d.M:ℝ) + δ := by
  have le : ∀ᶠ p in Watch.paper Z, Depth.price d.S (d.inUnits p) ≤ (d.M:ℝ) := by
    let g := (Subtype.val : d.S → Plane)
    filter_upwards [Watch.paper_star Z g 0] with p hi
    rw [Raw.binary_label] at hi
    have cap : d.inUnits p (Watch.Width.tag K d.S Bool) ≤ (d.M:ℝ) := by
      apply (div_le_iff₀' d.rate_pos_real).mpr
      refine hi.trans ?_
      simp only [g,dist_zero_right]
      exact d.scaled_box
    exact (mul_le_mul_of_nonneg_right cap HeightCount.log_pos.le).trans
      (mul_le_of_le_one_right (by positivity) HeightCount.log_upper)
  filter_upwards [d.need_fee Z le, d.act Z v (i := ticket L (T+U)) (j := ticket L T) (k := ticket L U)
    (Raw.obj_ne.mpr live) (Raw.obj_ne.mpr ht)
    (Raw.obj_ne.mpr hu) true
    (fun {_} e => Depth.binary Z v.val (L.map (returnTo d.y)) T U e) hd] with a ⟨p,eq,cost⟩ inc
  rw [←eq] at cost
  simp only [ite_true] at inc
  exact inc.trans (by gcongr)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
end
