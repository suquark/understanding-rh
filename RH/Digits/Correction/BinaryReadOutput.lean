import RH.Digits.Correction.BinaryRead
import RH.Digits.Correction.DenseSpeed
import RH.Digits.Splitting.BinaryChoicePlane
import RH.Digits.Parameters.BinaryCompute

/-!
The correction at the actual price site. The auxiliary label can be
added after all the other holdings. No prime test or multiplicity seed
is used for the price calculation.
-/

namespace UniformDigits.BinaryRead

open OneFan (Point)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} {I : Type} {b : ℤ}
  {J : Ice μ (ZMod 2)} {V W : View Plane I}

/-- Keep the price over the fixed field even when the input record
prints its own base b. Only the residue operation needs b = 2. -/
def atBase (J : Ice μ (ZMod 2)) (V : View Plane I) {b : ℤ} (hb : b = 2) :
    PositiveRead.Rules Cell I b where
  support := (rules J V).support
  hull := (rules J V).hull
  support_hull := (rules J V).support_hull
  read := (rules J V).read
  const := (rules J V).const
  localOp := (rules J V).localOp
  shrink := (rules J V).shrink
  merge := (rules J V).merge
  residue e := fun hx hy hz hu left right eq cover => by
    subst b
    exact (rules J V).residue e hx hy hz hu left right eq cover

open BinaryCompute

variable {v : Params} {n : ℕ}

theorem two (v : Params) : (v.q : ℤ) = 2 := by exact_mod_cast v.binary

/-- The endpoint is independent of the prime, the trimming and l. -/
def speed (v : Params) : Plane :=
  (32*(v.m:ℝ)) • axis

def plane (J : Ice μ (ZMod 2)) (v : Params) (before : V ≤ W) :
    OneHold.Plane (atBase J W (two v)) :=
  BinaryChoice.plane V (atBase J W (two v)) (support J W) (readLater J before)

private theorem axis_scale (a : ℝ) : !₂[a,0] = a • axis := by
  ext i
  fin_cases i <;> simp [axis]

theorem speed_eq (before : V ≤ W) :
    OneHold.binarySpeed (plane J v before) (OneLine.Scale.ofInput v) = Cell.seg (speed v) :=
  congrArg Cell.seg (axis_scale (32*(v.m:ℝ)))

theorem on_band (v : Params) {P : Point} (hp : (OneLine.Scale.ofInput v).D.box.Band P) :
    1 < 32 * (v.m:ℝ) * P.1 := by
  let D := (OneLine.Scale.ofInput v).D
  have h := (D.band hp).1
  have eq : D.q = 2 := by
    change ((v.q : ℤ) : ℝ) = 2
    rw [v.binary]
    norm_num
  rw [eq] at h
  change 1 / (8 * 2 * (v.m:ℝ)) < P.1 at h
  have hm : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  rw [div_lt_iff₀ (by positivity)] at h
  linarith only [h]

end
end UniformDigits.BinaryRead
