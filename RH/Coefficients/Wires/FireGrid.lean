module
public import RH.Geometry.Sharing.Bounds.PaperFace
public import RH.Coefficients.Masks.Proof
public import RH.Coefficients.Wires.FireView
public import RH.Coefficients.Payments.SectorIntegral
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (t : ℝ)
  (T : Bose R L X) (w : BoseWeight K L X)
def hotEntry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * plainSeries j₀ l (T.powers d.2))

def hotGrid : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.hotEntry j₀ w

variable [Finite L] [Finite X]
abbrev fire := P.bose j₀ t T w

attribute [local implicit_reducible] map
lemma hotGrid_fire :
    P.graded (T.hotGrid j₀ t w) = T.fire P j₀ t w := by
  have h : T.hotGrid j₀ t w = (T.map j₀).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map j₀ d.2).symm
  rw [h]
  rfl

lemma oldGrid_fire :
    P.graded (T.grid j₀ t) = T.fire P j₀ t 1 := by
  rw [← hotGrid_fire]
  congr 1
  refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
  simp [grid,plain,hotGrid,hotEntry]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
