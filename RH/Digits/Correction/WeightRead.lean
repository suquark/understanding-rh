import RH.Digits.Correction.WeightReadPieces
import RH.Digits.Correction.WeightTransportProgram

/-! Every transferred sum uses the same modulus. Both terminal sums
use the same earlier rows and cancel at the destination. -/
namespace UniformDigits.Weight.Holds
open OneFan (Point)
open OneLine (Scale)
open OneHold (Plane target dest binarySpeed)
open Finset

variable {I K : Type*} {v : Program.Params}
variable {H : PositiveRead.Rules K I (v.q : ℤ)} {g : Plane H}
variable {w : I → OneCompute.Input} {t : I → OneCompute.Fan}
variable (u : Holds v g w t)
local notation "s₀" => Scale.ofInput v
local notation "r₀" => OnePolynomial.r v.m v.h

theorem residue_power (v : Program.Params) :
    2 * Program.den v = (v.q : ℤ) ^ (Program.expo v + 1) := by
  rw [Program.den,v.binary,Nat.cast_ofNat,pow_succ']

theorem residues (aux : H.read (binarySpeed g s₀) (fun i => ((w i).A : ℤ)))
    (n : ℕ) (hn : 0 < n) (hr : n < r₀) :
    H.read (target u.fan g) (fun i => Program.q v (w i) n % (2 * Program.den v)) := by
  have hx := H.shrink (g.read u.left) (OneHold.left_target u.fan g u.xoff)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pair := u.pieces hn hr
    have hp := H.apply pair.1 (Program.rowScale v n * ·)
    have hq := H.apply pair.2.2 (Program.rowScale v n * ·)
    refine (Read.row _ (residue_power v) hp
      (u.on_previous aux (c:=1) ⟨zero_le_one,le_rfl⟩ hr.le) hq ?_
      (g.spoke _) (g.spoke _) (fun i => Program.program_read v (w i) n hn hr)
      (Parallel.holds (s:=s₀) u.fan g hn hr.le (c:=1) ⟨zero_le_one,le_rfl⟩
        (fun p h => u.below n hn hr.le p (not_lt.mpr (by rwa [one_mul] at h)))
        (fun p h => u.above n hn hr.le p (not_lt.mpr (by rwa [one_mul] at h))))).2
    exact Read.preceding hx fun k hk _ =>
      ih k (mem_Ico.mp hk).2 (mem_Ico.mp hk).1 ((mem_Ico.mp hk).2.trans hr)

theorem final_right (aux : H.read (binarySpeed g s₀) (fun i => ((w i).A : ℤ))) :
    H.read (target u.fan g) (fun i => Program.B v (w i) r₀ % (2 * Program.den v)) := by
  have hx := H.shrink (g.read u.left) (OneHold.left_target u.fan g u.xoff)
  exact Read.preceding hx fun k hk _ =>
    u.residues aux k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2

/-- The same expression Y occurs at both fraction endpoints. R uses only the
residue of B. No residue of the last second piece is requested. -/
theorem end_sum (aux : H.read (binarySpeed g s₀) (fun i => ((w i).A : ℤ)))
    (before : H.read (target u.fan g) (fun i => Program.B v (w i) r₀ % (2 * Program.den v)))
    {z : ℝ} (hz : z ∈ Set.Icc (s₀).D.lowerFrac (s₀).D.upperFrac)
    {b : I → ℤ} (cut : Chord g (s₀).D.layout.Z (u.fan.slope z) (fun i => Program.value v (w i) 1) b) :
    H.read (dest g) (fun i => (b i + Program.Y v (w i) r₀) % (2 * Program.den v)) := by
  have span := Parallel.coefficient (s₀).D hz
  have hc : Parallel.coef (s₀).D z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(div_nonneg (zero_le_one.trans (RowGrid.gt (s₀).D (s₀).D.r).le)
      (by norm_num)).trans span.1,span.2⟩
  have sums := Read.row _ (residue_power v)
    (g.read cut.low) (u.on_previous aux hc le_rfl) (H.apply (g.read cut.high) Neg.neg) before
    (g.spoke _) (g.spoke _) (fun i => by
      refine ⟨0, ?_⟩
      simp only [Program.Y, Program.value, ite_true, ite_eq_right (by decide : (1:ℕ) ≠ 0), Pi.sub_apply, mul_zero]
      linarith only [Program.gain_delta v (w i)])
    (Parallel.holds (s:=s₀) u.fan g (v.m_pos.trans_le v.row_bounds.1) le_rfl hc
      (fun p h => cut.down p (not_lt.mpr ((Parallel.side u.fan z p).1.mp h)))
      (fun p h => cut.up p (not_lt.mpr ((Parallel.side u.fan z p).2.mp h))))
  exact H.shrink sums.1 fun p => by
    rw [H.support_hull]
    exact Parallel.destination (s:=s₀) u.fan g span.1 p

include u in
theorem read_residue (aux : H.read (binarySpeed g s₀) (fun i => ((w i).A : ℤ))) :
    H.read (dest g) (fun i => Program.e v (w i) (t i) % (2 * Program.den v)) := by
  have before := u.final_right aux
  have order := (s₀).D.frac_range.2.1
  have upper := u.end_sum aux before ⟨order,le_rfl⟩ u.upperG
  have lower := u.end_sum aux before ⟨le_rfl,order⟩ u.final
  have kept := H.localOp upper lower (fun a b => (a-b) % (2 * Program.den v))
  simp only [Int.emod_sub_emod,Int.sub_emod_emod,add_sub_add_right_eq_sub] at kept
  exact kept

end UniformDigits.Weight.Holds
