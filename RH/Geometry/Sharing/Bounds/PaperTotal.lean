module
public import RH.Geometry.Sharing.Bounds.PaperBinary

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice 
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting 
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width

open Flat.Cap in
lemma nonnegative (s : Finset Plane) : 0 ≤ Flat.width s := by
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,empty_width]
  have h : Flat.width {x,x} ≤ Flat.width s := by
    apply (planar _).compare (planar _)
    intro g
    simpa [support_one] using le_support hx g
  simpa only [width_pair,dist_self] using h

lemma padded_depth {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (Nat.clog 2 (a^k):ℝ) * log 2 ≤ log 2 + (k:ℝ) * log a := by
  have estimate : 2 ^ Nat.clog 2 (a^k) ≤ 2 * a^k := by
    rcases (Nat.one_le_iff_ne_zero.mpr (pow_pos ha k).ne').eq_or_lt with h|h
    · rw [← h]
      decide
    have le := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) h
    have pos := Nat.clog_pos (show 1 < 2 by decide) h
    nth_rw 1 [← Nat.succ_pred_eq_of_pos pos]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ le.le
  have h := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr estimate)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num)
    (by positivity),log_pow,log_pow] at h
  exact h

end Width
end Certified.Watch
end
