import RH.Digits.Correction.WeightReadTerms
import RH.Digits.Correction.DenseSpeed
import RH.Digits.Rows.WeightProgram
import RH.Digits.Holdings.WeightHolds
import RH.Digits.Holdings.TapeGeometry

/-! Each ordinary row supplies its first piece at the common site W. -/
namespace UniformDigits.Weight.Holds
open OneFan (Point)
open OneLine (Scale)
open OneHold (Plane tilted binarySpeed)
open OnePolynomial (r)

variable {I K : Type*} {v : Program.Params}
variable {H : PositiveRead.Rules K I (v.q : ℤ)} {g : Plane H}
variable {w : I → OneCompute.Input} {t : I → OneCompute.Fan}
variable (u : Holds v g w t)
local notation "s₀" => Scale.ofInput v
local notation "r₀" => r v.m v.h

/-- Ordinary rows keep both pieces. Only the first one is
also needed at the common site W to evaluate later rows. -/
theorem pieces {n : ℕ} (hn : 0<n) (hr : n<r₀) :
    H.read (u.U n) (fun i => Program.S v (w i) n) ∧
    H.read (Tape.Geometry.W s₀ g) (fun i => Program.S v (w i) n) ∧
    H.read (u.W n) (fun i => Program.C v (w i) n) := by
  have first := g.read (u.low n hn hr.le)
  have west := g.read (u.west n hn hr)
  have second := H.apply (g.read (u.high n hn hr.le)) Neg.neg
  simpa only [Program.split_eq _ _ _ hn hr, neg_neg] using
    And.intro first (And.intro west second)

/-- Row zero is the input y. Each later first piece is available both
at its split and at W, which together cover the requested segment. -/
theorem earlier {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hr : n≤r₀)
    (j : ℕ) (hj : j<n) :
    H.read (tilted u.fan g c n) (fun i => Program.S v (w i) j) := by
  by_cases h : j=0
  · simp only [h, Program.S_zero]
    exact H.shrink (g.read u.right) (Tape.Geometry.initial_cover (s := s₀) u.fan g hc hr u.yoff)
  have pos := Nat.pos_of_ne_zero h
  have jlt := hj.trans_le hr
  have pair := u.pieces pos jlt
  exact Read.earlier_mod pair.1 pair.2.1
    (Tape.Geometry.earlier_cover (s := s₀) u.fan g hc hj hr (u.below j pos jlt.le))

theorem on_previous (aux : H.read (binarySpeed g s₀) (fun i => ((w i).A : ℤ)))
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) {n : ℕ} (hr : n≤r₀) :
    H.read (tilted u.fan g c n) (fun i => Program.Y v (w i) n) := by
  have pad := Read.earlier_mod (g.read u.label) aux
    (OneHold.binary_pad_cover (s := s₀) u.fan g (by exact_mod_cast v.binary) hc hr u.xoff)
  exact Read.contribution pad (u.earlier hc hr)

end UniformDigits.Weight.Holds
