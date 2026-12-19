module
public import RH.Coefficients.Payments.SectorWeighted
public import RH.Coefficients.Grading.SectorFamilyReindex
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

open Bose
variable {Y : Type} [Finite Y] (j : R →+* K) (t : ℝ)
attribute [local implicit_reducible] Bose.map Bose.comap Bose.prod

def readout (hv : IsNonarchimedean v) : WRead G R K L where
  run T w := r.bose j t T w
  equiv {X Y _ _} T U e g hl hr ht hk w := by
    let D : Deg X T.I ≃+ Deg Y U.I :=
      AddEquiv.prodCongr (Finsupp.domCongr e) (Finsupp.domCongr g)
    refine r.graded_reindex hv _ _ (Equiv.refl L) D ?_ ?_ ?_ ?_
    · change T.label.center = U.label.center
      rw [hl]
    · ext s x y
      simp only [View.rel_comap,degreeView_rel]
      change ((∀ k, s = (T.row k).site → x.1 k = y.1 k) ∧
        (∀ k, s = (T.loc k).site → x.2 k = y.2 k)) ↔
        ((∀ k, s = (U.row k).site → x.1 (e.symm k) = y.1 (e.symm k)) ∧
        (∀ k, s = (U.loc k).site → x.2 (g.symm k) = y.2 (g.symm k)))
      rw [← e.forall_congr_right,← g.forall_congr_right]
      simp only [hr,ht,Equiv.symm_apply_apply]
    · intro l d
      have power : Signal.rename e (T.powers d.2) =
          U.powers (Finsupp.equivMapDomain g d.2) := by
        simp only [powers,Finsupp.prod_equivMapDomain,map_finsuppProd,map_pow,hk]
      erw [Bose.graded_coeff,Bose.graded_coeff,Bose.powers_map,Bose.powers_map]
      change MvPowerSeries.coeff d.1 (w l * (Signal.map j (T.powers d.2) l : MvPowerSeries X K)) =
        MvPowerSeries.coeff (Finsupp.equivMapDomain e d.1)
         (BoseWeight.rename e w l * (Signal.map j (U.powers (Finsupp.equivMapDomain g d.2)) l : MvPowerSeries Y K))
      rw [←power,Signal.map_rename,Signal.rename_apply,BoseWeight.rename_apply,
        ←MvPowerSeries.rename_coe,←map_mul]
      erw [Finsupp.equivMapDomain_eq_mapDomain,←Finsupp.embDomain_eq_mapDomain e.toEmbedding]
      exact (MvPowerSeries.coeff_embDomain_rename e.toEmbedding _ d.1).symm
    intro d
    change T.score t d = U.score t
      (Finsupp.equivMapDomain e d.1,Finsupp.equivMapDomain g d.2)
    simp only [Bose.score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finsupp.sum_equivMapDomain,hr,ht]
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
