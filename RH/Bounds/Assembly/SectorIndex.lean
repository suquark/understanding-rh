module
public import RH.Bounds.Assembly.DemandPocket
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

variable (D : Paired Z j ρ G)
variable {L α : Type} [Fintype L] [Fintype α]
    (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ) (t : ℝ)

def riseIndex (j : 𝓞 ℚ →+* K) (a : (Ice.listFor ρ V M x t).LiveTest) :
    (data j V M x t).LiveTest := by
  let n := a.val.1
  let d := a.val.2
  let A := Ice.listFor ρ V M x t
  let B := data j V M x t
  let T := (V.maskBose M x).graded t 1
  let Y := T.sectorView n d
  let U := Y.expand (T.sector n d)
  have eA : (A.sectorView n d).expand (A.sector n d) = ρ ∘ U :=
    lifted V M x t ρ (n:=n) d
  have eB : (B.sectorView n d).expand (B.sector n d) = j ∘ U :=
    lifted V M x t j (n:=n) d
  have a₀ : (A.sectorView n d).expand (A.sector n d) ≠ 0 :=
    ((A.sectorView_separates _ _).expand_eq_zero _).not.mpr a.prop.2
  have nz : ρ ∘ U ≠ 0 := eA ▸ a₀
  have lift : j ∘ U ≠ 0 := Visit.faithful j (Visit.valid ρ nz)
  have nb : B.sector n d ≠ 0 := by
    rw [← eB] at lift
    exact ((B.sectorView_separates _ _).expand_eq_zero _).not.mp lift
  exact ⟨⟨n,d⟩,a.prop.1,nb⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
