-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Coefficients.Sectors.Product
import all RH.Coefficients.Sectors.Product
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable (huv : IsNonarchimedean v)
variable {L' Y J : Type} [Finite L'] [Finite Y] [Finite J]
  (a : Graded K L X I) (b : Graded K L' Y J)

include huv in
theorem split_sector (n : ℕ) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    ((a.prod b).sector n d ≠ 0 ↔
     a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0) ∧
    ((a.prod b).sector n d ≠ 0 → ∀ᶠ u in G,
      r.seen ((a.prod b).sectorView n d) ((a.prod b).sector n d) u =
      r.seen (a.sectorView n (split d).1) (a.sector n (split d).1) u +
      r.seen (b.sectorView n (split d).2) (b.sector n (split d).2) u) := by
  let e : (Fin n → L × L') × Word n d ≃
      ((Fin n → L) × Word n (split d).1) × ((Fin n → L') × Word n (split d).2) :=
    ((Equiv.prodCongr (.arrowProdEquivProdArrow ..)
      ((Word.congr split n d).trans (Word.prodEquiv ..))).trans (.prodProdProdComm ..))
  have hv : ((a.sectorView n (split d).1).prod (b.sectorView n (split d).2)).comap e =
      (a.prod b).sectorView n d := by
    unfold sectorView
    rw [split_view, show (a.prod b).label = a.label.prod b.label from rfl, View.center_prod]
    ext s u v
    simp only [View.rel_comap, View.rel_pow, View.rel_prod, forall_and]
    rw [and_and_and_comm]
    rfl
  have ht (x) : (a.prod b).sector n d x = tmul (a.sector n (split d).1) (b.sector n (split d).2) (e x) := by
    simp only [tmul, sector, ← Finset.prod_mul_distrib]
    rfl

  have iff : (a.prod b).sector n d ≠ 0 ↔
      a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0 := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := Function.ne_iff.mp h
      rw [ht] at hx
      exact ⟨fun ha => hx (by simp [ha]),fun hb => hx (by simp [hb])⟩
    rintro ⟨ha,hb⟩ h
    obtain ⟨x,hx⟩ := Function.ne_iff.mp ha
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hb
    have eq := congrFun h (e.symm (x,y))
    rw [ht,e.apply_symm_apply] at eq
    exact mul_ne_zero hx hy eq
  refine ⟨iff,fun h => ?_⟩
  obtain ⟨ha,hb⟩ := iff.mp h
  filter_upwards [r.view_equiv huv e hv ht,
    r.view_prod huv (a.sectorView n (split d).1) (b.sectorView n (split d).2)
      (a.sector n (split d).1) (b.sector n (split d).2)] with u p q
  have eq := p.trans q
  rw [r.view_live _ _ (sector_live _ h),r.view_live _ _ (sector_live _ ha),
    r.view_live _ _ (sector_live _ hb),←WithBot.coe_add] at eq
  exact WithBot.coe_eq_coe.mp eq
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
