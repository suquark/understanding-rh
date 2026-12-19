module
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Prices.Places.Descent.VFold
public import RH.Coefficients.Sectors.Transform
import all RH.Coefficients.Sectors.Comparison
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {L X I : Type} [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

open Graded.Transform Envelope
variable (hv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite Y] [Finite J] [Finite L']
  {a : Graded K L X I} {b : Graded K L' Y J}
  {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)

omit [Finite L] in
include hv in
theorem output_pow (m n : ℕ) (e : Deg Y J) (hb : b.sector n e ≠ 0) :
    ∀ᶠ u in G, ↑((m:ℝ)*r.seen (b.sectorView n e) (b.sector n e) u) ≤
      r.view (T.dstView m n e) (T.output m n e) u := by
  let V := b.sectorView n e
  let B := b.sector n e
  have h : View.push T.attach (tpow B m) = T.output m n e := by
    funext y
    by_cases h : y ∈ Set.range T.attach
    · obtain ⟨x,rfl⟩ := h
      rw [View.push_injective _ T.attach_injective, T.output_attach]
    rw [View.push_of_notMem _ _ h]
    exact (not_ne_iff.mp (mt (T.mem_range_attach y) h)).symm
  have res : (T.dstView m n e).IRes (disc hv) (T.output m n e) (V.pow m) (tpow B m) :=
    h ▸ View.ires_of_push (disc hv) (tpow B m) T.attach T.sectorView_le
  filter_upwards [r.view_pow hv _ _ (sector_live b hb) m, r.view_ires hv res] with u pow le
  exact pow.symm.le.trans le

include hv in
theorem source_limit (m n : ℕ) (e : Deg Y J) (d : Deg X I) :
    ∀ᶠ u in G, r.view (T.dstView m n e) (T.piece m n e d) u ≤
        r.view (a.sectorView (m*n) d) (a.sector (m*n) d) u := by
  apply r.view_ires hv
  let := Fintype.ofFinite (Indices L (m * n) d)
  let f := T.φ.codRestrict (disc hv) T.hv
  refine View.ires_kernel_image (L:=T.extraLayout m n e) (W:=T.B.pow (m*n))
    (f:=fun x => T.f ∘ x.1) ?_ ((T.pure m n d e).hom f) ?_
  · exact fun _ _ _ h i => T.hf (h.1 i)
  intro y z
  rw [Graded.Transform.piece, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Graded.Transform.term, Finset.prod_mul_distrib, ← map_prod]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
