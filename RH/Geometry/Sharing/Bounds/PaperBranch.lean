module
public import RH.Geometry.Sharing.Bounds.PaperBose
public import RH.Coefficients.Bose.Gates
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {K : Subfield ℂ} [NumberField K] {R L X Y : Type} [CommRing R]

section
variable {F : Type} [Field F] (j : R →+* F)

def plainSeries (l : L) : Signal R L X →+* MvPowerSeries X F :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map j))

lemma plainSeries_C (l : L) (z : L → R) :
    plainSeries j l (X := X) (Signal.C z) = MvPowerSeries.C (j (z l)) := by
  change (↑(Signal.map j (Signal.C (X:=X) z) l) : MvPowerSeries X F) = _
  rw [Signal.map_C, Signal.C_apply, MvPolynomial.coe_C]
  rfl

lemma plainSeries_var (l : L) (x : X) :
    plainSeries (L:=L) j l (Signal.var x) = MvPowerSeries.X x := by
  change (↑(Signal.map j (Signal.var x) l) : MvPowerSeries X F) = _
  rw [Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]

lemma plainSeries_rename [Finite X] (l : L) (f : X → Y) (z : Signal R L X) :
    plainSeries j l (Signal.rename f z) = MvPowerSeries.rename f (plainSeries j l z) := by
  change ↑(Signal.map j (Signal.rename f z) l) =
    MvPowerSeries.rename f (↑(Signal.map j z l) : MvPowerSeries X F)
  rw [Signal.map_rename,Signal.rename_apply,MvPowerSeries.rename_coe]

def plain (T : Bose R L X) (l : L) (d : Deg X T.I) : F :=
  MvPowerSeries.coeff d.1 (plainSeries j l (T.powers d.2))

def grid (T : Bose R L X) (t : ℝ) : Graded F L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.plain j
end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
