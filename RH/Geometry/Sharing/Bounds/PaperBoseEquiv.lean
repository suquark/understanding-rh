module
public import RH.Geometry.Sharing.Bounds.PaperBose
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {R L L' X Y : Type} [CommRing R] [Finite X] [Finite Y]
  (T : Bose R L X) (U : Bose R L' Y) (t : ℝ)
variable {K : Subfield ℂ} [NumberField K] [Finite L] [Finite L']
  (Z : Kit K) (j : R →+* K)

attribute [local implicit_reducible] map comap prod

omit [Finite X] [Finite Y] [Finite L] [Finite L'] in
private theorem rename_powers (f : L ≃ L') (e : X ≃ Y) (g : T.I ≃ U.I)
    (hk : ∀ i, Signal.rename e (T.tap i) = Signal.comap f (U.tap (g i)))
    (d : T.I →₀ ℕ) :
    Signal.rename e (T.powers d) =
      Signal.comap f (U.powers (Finsupp.equivMapDomain g d)) := by
  simp only [powers,Finsupp.prod_equivMapDomain,map_finsuppProd,map_pow,hk]

theorem reader_equiv (f : L ≃ L') (e : X ≃ Y) (g : T.I ≃ U.I)
    (hl : T.label = U.label.comap f)
    (hr : ∀ x, U.row (e x) = T.row x)
    (ht : ∀ i, U.loc (g i) = T.loc i)
    (hk : ∀ i, Signal.rename e (T.tap i) = Signal.comap f (U.tap (g i))) :
    T.reader t Z j = U.reader t Z j := by
  let D : Deg X T.I ≃+ Deg Y U.I :=
    AddEquiv.prodCongr (Finsupp.domCongr e) (Finsupp.domCongr g)
  refine Graded.reader_reindex Z _ _ f D ?_ ?_ ?_ ?_
  · change T.label.center = U.label.center.comap f
    rw [hl]
    ext
    simp
  · ext s x y
    simp only [View.rel_comap,degreeView_rel]
    change ((∀ k, s = (T.row k).site → x.1 k = y.1 k) ∧
      (∀ k, s = (T.loc k).site → x.2 k = y.2 k)) ↔
      ((∀ k, s = (U.row k).site → x.1 (e.symm k) = y.1 (e.symm k)) ∧
      (∀ k, s = (U.loc k).site → x.2 (g.symm k) = y.2 (g.symm k)))
    rw [← e.forall_congr_right,← g.forall_congr_right]
    simp only [hr,ht,Equiv.symm_apply_apply]
  · intro l d
    have eq := congrFun (rename_powers T U f e g hk d.2) l
    rw [Signal.rename_apply,Signal.comap_apply] at eq
    have mc (F : Bose R L X) (l : L) (r : Deg X F.I) :
        ((F.map j).graded t 1).coeff l r = j ((F.graded t 1).coeff l r) := by
      simpa only [map_one] using F.graded_map_coeff t j 1 l r
    rw [mc]
    have h := U.graded_map_coeff t j 1 (f l) (D d)
    rw [map_one] at h
    rw [h]
    apply congrArg j
    simp only [graded_coeff,Pi.one_apply,one_mul,MvPolynomial.coeff_coe]
    change (T.powers d.2 l).coeff d.1 =
      (U.powers (Finsupp.equivMapDomain g d.2) (f l)).coeff (Finsupp.equivMapDomain e d.1)
    rw [←eq,Finsupp.equivMapDomain_eq_mapDomain,MvPolynomial.coeff_rename_mapDomain e e.injective]
  intro d
  change T.score t d = U.score t
    (Finsupp.equivMapDomain e d.1,Finsupp.equivMapDomain g d.2)
  simp only [score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Finsupp.sum_equivMapDomain,hr,ht]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
