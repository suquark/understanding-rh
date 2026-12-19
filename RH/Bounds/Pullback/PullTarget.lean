module
public import RH.Bounds.Pullback.PullExact
public import RH.Bounds.Pullback.PullCharge
public import RH.Digits.Residues.Survey.ResidueBase
public import RH.Certificates.Logarithms.Rounding
import Mathlib.Tactic.Linarith

/-! Each left side is either a fixed scalar or the price of the
centered table plus a scalar. Only the scalar needs approximation.
All indices and constants are chosen before a price row is read. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open Issue Residue Real
abbrev Formula := ℕ → Lin Reading

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

def Quotes (f : Formula) (a : Unified.Row K → ℝ) :=
  ∀ k (x : Unified.Row K), |(f k).eval (Claim.old w x) - a x| ≤
    (PriceDescent.Grid.rounding k).val

def fixed (f : Estimate) : Formula :=
  fun k => .const (f.atLevel (2*k+1))

private theorem accuracy (k : ℕ) :
    (1:ℝ) / ((↑(2*k+1:ℕ):ℝ)+1) ≤ (PriceDescent.Grid.rounding k).val := by
  have lo : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [PriceDescent.Grid.rounding,Amount.val_scale,Amount.val_nat]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (show 0 ≤ (1:ℝ)/(k+1) by positivity))
  exact le_of_eq (by field_simp;ring)

theorem fixed_ok {f : Estimate} {a : ℝ} (h : f.Gets a) :
    Quotes w (fixed f) (fun _ => a) :=
  fun k _ => (h _).trans (accuracy k)

variable {L : Type} (book : Data L)

def line (f : Estimate) : Formula :=
  fun k => .plus (.var (Issue.global (table book).c)) (fixed f k)

theorem line_ok [Finite L] {V : View Plane L}
    (printed : Shows book.cols V.center) {f : Estimate} {a : ℝ} (h : f.Gets a) :
    Quotes w (line book f)
      (fun x => x.H (Watch.seen V.center (1:L → K)) + a) := by
  intro k x
  have t := identity book w printed
  rw [View.center_center] at t
  change |x.H (RationalRead.seen w (table book).c) + (fixed f k).eval (Claim.old w x) - _| ≤ _
  rw [t,add_sub_add_left_eq_sub]
  exact fixed_ok w h k x

end ExactPrice.Pullback
end
