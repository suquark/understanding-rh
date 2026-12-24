-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Digits.Residues.Propagation.UMix
import RH.Coefficients.Masks.Integrable
import RH.Coefficients.Masks.Affine
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
open Bose BoseInsertion
variable {J}

theorem scale_views {α : Type} [Finite α] (ht : 0 < t)
    (V : View Plane E) (m : α → Mask) (x : α → E → ZMod q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (avg : ∀ i, u * b i + v * c i = 1)
    {B C : Ω → ℝ}
    (hB : (count J V (fun i ↦ (m i).scale (b i) (hb i)) x t) ≤
      showRows G (fun _ : Unit => B))
    (hC : (count J V (fun i ↦ (m i).scale (c i) (hc i)) x t) ≤
      showRows G (fun _ : Unit => C)) :
    (count J V m x t) ≤ showRows G (fun _ : Unit => fun z => u * B z + v * C z) := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have eqn (i : α) (a : Pair) :
      u • (b i • a) + v • (c i • a) = a := by
    rw [smul_smul, smul_smul, ← add_smul, avg, one_smul]
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  have side : bill m t = u * bill m₁ t + v * bill m₂ t := by
    simp only [Bose.Paper.bill,finsum_eq_sum_of_fintype,Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile]
    rw [(m i).flat_dummyProfile.quote_smul ht (hb i),
      (m i).flat_dummyProfile.quote_smul ht (hc i),← mul_assoc,← mul_assoc v,← add_mul,avg,one_mul]
  refine mix_views (J:=J) (T:=V.maskBose m x) hu hv hs W₁.row W₂.row W₁.loc W₂.loc
    side ?_ ?_ hB hC
  · rintro (_ | ⟨i,y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i,a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc]
    exact eqn ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
