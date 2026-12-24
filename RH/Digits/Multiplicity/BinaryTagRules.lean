import RH.Coefficients.FiniteCuts.Products.StripAccept
import RH.Digits.Multiplicity.OneLine
import RH.Coefficients.FiniteCuts.Tables.Narrow
import RH.Bounds.PrimePowers.High.Statement
import RH.Bounds.PrimePowers.Low.Frob

/-! Fixed-height tests on the actual system. -/

namespace UniformDigits.BinaryTag

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open FiniteCuts FiniteCuts.Tables
open scoped RealInnerProductSpace
open OneFan (Point)
noncomputable section

variable {R I X : Type} [CommRing R]
def coords (p : Plane) : Point := (p 0,p 1)

theorem plane_coords (p : Plane) : !₂[(coords p).1,(coords p).2] = p := by
  ext i
  fin_cases i <;> rfl

def pre (D : Unit → Point → Prop) : Set Plane := {p | D () (coords p)}

def cuts (L : ℕ → OneBox.Layout) (j : ℕ) : Scene.Line := ⟨(L j).box.ξ,(L j).box.ξ_pos⟩

def rules (T : Planar.Test R I X) (L : ℕ → OneBox.Layout) (m : ℕ) :
    TagStep.Rules (Form R I) Point Unit m where
  F x j D := Direct.Test T m (cuts L) j x (pre D)
  zero h := Direct.Test.zero h
  add := Direct.Test.add
  neg := Direct.Test.neg
  ordinary h hx := hx.ordinary h
  lower hi h hx := hx.lower hi h
  weak hx h := hx.weak fun _ hu => h () _ hu
  meet hx hy h := hx.meet hy fun _ hu => h () _ hu.1 hu.2
  coarse hx hy h := hx.coarse hy fun u hu v hv => h () (coords u) (coords v) hu hv
  sharp _ _ k hx hy lx ly h :=
    Direct.Test.product k hx hy lx ly fun u hu v hv w => h () (coords u) (coords v) hu hv w

theorem horizontal (T : Planar.Test R I X) (L : ℕ → OneBox.Layout)
    (j : ℕ) (x : I → R) :
    OneFan.Horizontal (D := L j) (rules T L (L j).m) (MvPolynomial.C x)
      (takeLeft R I j x) (takeRight R I j x) := by
  refine ⟨(Tables.pieces j x).symm, ?_⟩
  intro i A h
  change Direct.Test T _ (cuts L) i (MvPolynomial.C x) (pre A) at h
  exact h.slice j

/-- Embed the integer assignment functions without evaluating any cut. -/
def cast (R I : Type) [CommRing R] : (I → ℤ) →+* Form R I :=
  MvPolynomial.C.comp ((Int.castRingHom R).compLeft I)

end
end UniformDigits.BinaryTag
