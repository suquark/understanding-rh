module
public import RH.Coefficients.Payments.SectorCharge
public import RH.Coefficients.Payments.SectorIntegral
public import RH.Coefficients.Bose.Basic
public import RH.Coefficients.Bose.TapPL

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
variable {Ω : Type*} {G : Filter Ω} {R K L X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

open Score

structure Weighted (D : LocalData R K p) (P : AbsoluteValue K ℝ) (t : ℝ) (L X : Type) where
  T : Bose R L X
  ρ : X → ℝ
  γ : T.I → ℝ
  valid : ∀ i, payable D P t ρ (γ i) (T.tap i)

namespace Weighted
variable (U : Weighted D P t L X)
def atScale (r : ℝ) := tilt U.T U.ρ U.γ r

def zero (h : D.Scalar t P H) (T : Bose R L X) : Weighted D P t L X :=
  ⟨T,fun _ => 0,fun _ => 0,fun _ => payable.zero_rows h _⟩

@[simp] theorem zero_eval (h : D.Scalar t P H) (T : Bose R L X) (r : ℝ) :
    (zero h T).atScale r = T := by
  simp [zero,atScale,tilt]

structure Into (V : Weighted D P t L Y) (e : X → Y) : Prop where
  deg : ∀ i, V.ρ (e i) = U.ρ i
  go : ∀ r, (U.atScale r).Embeds (V.atScale r) e

theorem Into.refl : U.Into U id := ⟨fun _ => rfl,fun _ => .refl _⟩

variable {U} {V : Weighted D P t L Y} {W : Weighted D P t L Z} {e : X → Y} {j : Y → Z}

theorem Into.trans (h : U.Into V e) (g : V.Into W j) : U.Into W (j ∘ e) :=
  ⟨fun _ => (g.deg _).trans (h.deg _),fun _ => (h.go _).trans (g.go _)⟩

theorem Into.pay [Finite X] (hv : IsNonarchimedean P) (h : U.Into V e)
    {a : ℝ} {x : Signal R L X} (hx : payable D P t U.ρ a x) :
    payable D P t V.ρ a (Signal.rename e x) := by
  intro l
  rw [D.image_rename]
  exact (hx l).rename hv (fun i => by rw [h.deg])
end Weighted

structure Comparison (G : Filter Ω) (D : LocalData R K p) (t : ℝ) (L : Type) where
  hot : WRead G R K L
  cold : WRead G R K L
  P : AbsoluteValue K ℝ
  H : AbsoluteValue K ℝ
  scalar : D.Scalar t P H
  terminal : ∀ {X : Type} [Finite X] (U : Weighted D P t L X) (w : BoseWeight K L X),
    (∀ l, Pays P (fun i => U.ρ i/t) 0 (w l)) →
    hot.run (U.atScale 1) w ≤ cold.run (U.atScale (D.fraction t)) w

namespace Comparison
abbrev Space (J : Comparison G D t L) (X : Type) := Weighted D J.P t L X
def basic (J : Comparison G D t L) (T : Bose R L X) : J.Space X := Weighted.zero J.scalar T
end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Filter Bose.Paper
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
variable {R L : Type} [CommRing R] [Finite L]
variable {P H : AbsoluteValue K ℝ} (hot : Family G P (id : Plane → Plane))
  (cold : Family G H (id : Plane → Plane))
variable {p : ℕ} [Fact p.Prime] (D : LocalData R K p) {t : ℝ}

def comparison (scalar : D.Scalar t P H) (hw : IsNonarchimedean H) (cover : hot.Covers cold (D.fraction t)) :
    Comparison G D t L where
  hot := hot.readout D.φ t scalar.ultra
  cold := cold.readout D.φ t hw
  P := P
  H := H
  scalar := scalar
  terminal U w h := hot.weighted_bose cold scalar cover U.T U.ρ U.γ w U.valid h

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
end
