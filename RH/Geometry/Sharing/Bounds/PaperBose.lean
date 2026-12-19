module
public import RH.Geometry.Sharing.Models.PaperReindex
public import RH.Coefficients.Bose.Coeff
import all RH.Coefficients.Bose.Products
import RH.Coefficients.Sectors.Split
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
attribute [local implicit_reducible] prod map
variable {R L L' X Y : Type} [CommRing R] [Finite X] [Finite Y]
  (T : Bose R L X) (U : Bose R L' Y) (t : ℝ)

private lemma coeff_prod_one (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    ((T.prod U).graded t 1).coeff l (Graded.split.symm (d, e)) =
      (T.graded t 1).coeff l.1 d * (U.graded t 1).coeff l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd,graded_coeff,powers_prod,Pi.one_apply,one_mul,Pi.mul_apply,
    Signal.comap_apply,Signal.rename_apply,MvPolynomial.coe_mul,← MvPowerSeries.rename_coe]
  exact SeriesBlocks.coeff_block_mul d.1 e.1 ..

theorem graded_prod_one :
    (T.prod U).graded t 1 = (T.graded t 1).prod (U.graded t 1) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    change (T.prod U).score t _ = T.score t (split _).1 + U.score t (split _).2
    rw [score_prod,AddEquiv.apply_symm_apply]
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    rw [coeff_prod_one]
    simp only [Graded.prod,AddEquiv.apply_symm_apply]

variable {K : Subfield ℂ} [NumberField K] [Finite L] [Finite L']
  (Z : Kit K) (j : R →+* K)

def reader := ((T.map j).graded t 1).reader Z

theorem reader_prod : (T.prod U).reader t Z j = T.reader t Z j + U.reader t Z j := by
  have eq : (T.prod U).map j = (T.map j).prod (U.map j) := by
    refine Bose.ext rfl rfl rfl HEq.rfl (heq_of_eq ?_)
    funext i
    rcases i with i|i
    · exact congrArg (Signal.comap Prod.fst) (Signal.map_rename Sum.inl j (T.tap i))
    · exact congrArg (Signal.comap Prod.snd) (Signal.map_rename Sum.inr j (U.tap i))
  refine (congrArg (fun W : Bose K (L × L') (X ⊕ Y) => (W.graded t 1).reader Z) eq).trans ?_
  rw [graded_prod_one,Graded.reader_prod]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
