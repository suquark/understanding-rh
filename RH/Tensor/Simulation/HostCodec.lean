module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.Host
import RH.Tensor.Grammar.DSLArithmetic
import RH.Tactics.Diagonal

/-!
# Host codec bounds

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

open Codec

set_option exponentiation.threshold 6000

variable (s : Scale) {w : ℕ}

theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]

theorem pin_index_len : Nat.clog 2 (s.D+1) ≤ 2*s.L+1 := by
  rw [ Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])

theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  exact ((fast_fin _).prod fast_bool).mono (by diag_bound s [s.pin_index_len])

theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by diag_bound s)

end Scale

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
