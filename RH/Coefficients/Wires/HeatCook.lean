module
public import RH.Coefficients.Wires.HeatBase
public import RH.Coefficients.Weights.FireModel
public import RH.Geometry.Sharing.Lanes.PaperBounded

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
open Bose Panel Graded
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
    {R : Type} [CommRing R] (S : Cook R K G v₀)

abbrev WireLengths (D : Ω → Plane → ℝ) := S.P.WireLengths D

theorem wire_rows (D : Ω → Plane → ℝ) (hw : S.WireLengths D) (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) =
      showRows G (fun _ : Unit => fun u => Word.wireValue (D u d.site) (d.b/S.t)) := by
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    fire_model_wire_rows S.P S.j S.hnv D hw S.ht c (c + d) (by simpa using hd)

theorem wire_bounded (D : Ω → Plane → ℝ) (hw : S.WireLengths D)
    (c a : Pair) (ha : a.b < c.b) :
    Bounded (S.scalar c (fun _ : Unit => a)) := by
  obtain ⟨B, _, hl⟩ := hw.bound (a.site - c.site)
  have hb := div_neg_of_neg_of_pos (sub_neg.mpr ha) S.ht
  refine ⟨S.scalar_nonneg c _, B^2 / (-((a.b-c.b)/S.t)), ?_⟩
  unfold scalar cost
  rw [fire_model_wire_rows S.P S.j S.hnv D hw S.ht c a ha, value, le_rows]
  apply Costs.of_le
  intro _
  refine ⟨(), ?_⟩
  filter_upwards [hl] with u hu
  rw [add_zero]
  exact Word.wireValue_le hu.1 hu.2 hb

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
end
