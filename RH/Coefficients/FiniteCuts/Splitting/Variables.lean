-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.FiniteCuts.Splitting.Scene
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! One indeterminate for each requested pair of a line and an integer label. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

abbrev Key (R L : Type) := ℕ × (L → R)
abbrev Form (R L : Type) [CommRing R] := MvPolynomial (Key R L) (L → R)

def takeRight (R L : Type) [CommRing R] (c : ℕ) (x : L → R) : Form R L :=
  MvPolynomial.X (c,x)
def takeLeft (R L : Type) [CommRing R] (c : ℕ) (x : L → R) : Form R L :=
  MvPolynomial.C x - takeRight R L c x

variable {R L M Y : Type} [CommRing R]

theorem pieces (c : ℕ) (x : L → R) :
    takeLeft R L c x + takeRight R L c x = MvPolynomial.C x :=
  sub_add_cancel ..

def coeffAt (c : M → L) : (L → R) →ₐ[R] Signal R M Y where
  toFun x := Signal.C (x ∘ c)
  map_zero' := map_zero Signal.C
  map_one' := map_one Signal.C
  map_add' x y := map_add Signal.C (x ∘ c) (y ∘ c)
  map_mul' x y := map_mul Signal.C (x ∘ c) (y ∘ c)
  commutes' _ := rfl

abbrev evaluate (c : M → L) (z : Key R L → Signal R M Y) :
    Form R L →ₐ[R] Signal R M Y := MvPolynomial.aevalTower (coeffAt c) z

theorem labels (c : M → L) (z : Key R L → Signal R M Y) (x : L → R) :
    evaluate c z (MvPolynomial.C x) = Signal.C (x ∘ c) := by
  rw [evaluate,aevalTower_C]
  rfl

theorem centered {U : Bose R M Y} {c : M → L} {z : Key R L → Signal R M Y}
    (hz : ∀ k, U.Taps (z k) 0) (f : Form R L) :
    U.Taps (evaluate c z f) 0 := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [labels]; exact Taps.center _
  | add f g a b => rw [map_add]; exact a.add b
  | mul_X f k a =>
    rw [map_mul,evaluate,aevalTower_X]
    simpa using! Taps.mul (s:=0) (a:=0) (b:=0) a (hz k)
end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
