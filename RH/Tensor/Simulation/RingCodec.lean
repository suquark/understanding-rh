module
public import RH.Tensor.Simulation.RingSpec
public import RH.Tensor.Simulation.HostVerify
import RH.Tactics.Diagonal

/-! Local station formats. The original star fits, including all proposed
neighbour states. Each station has three copies of it at the far ends. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
set_option exponentiation.threshold 6000

variable (s : Scale) {w : ℕ}

theorem slot_len : Nat.clog 2 s.L ≤ s.L :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le

theorem header_len : (headerCodec s).len ≤ 4*s.L+3 := by
  simp only [headerCodec, siteCodec, len_prod, len_fin, len_bool, s.pid_len]
  have := s.pin_index_len
  have := slot_len s
  omega

theorem cables_len : (cablesCodec s).len = 3*s.n := by
  simp [cablesCodec, Dir, len_pi]

theorem fast_siteCodec : (siteCodec s).Fast w (s.B (10^8)) :=
  (s.fast_pidCodec.prod (fast_fin _)).mono (by diag_bound s [slot_len s])

theorem fast_headerCodec : (headerCodec s).Fast w (s.B (10^9)) :=
  ((fast_siteCodec s).prod (fast_bool.prod s.fast_pinCodec)).mono (by diag_bound s)

theorem fast_cablesCodec : (cablesCodec s).Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by simp only [Dir, Nat.card_fin]; diag_bound s)

theorem fast_invocCodec : (invocCodec s).Fast w (s.B (peak+10^9)) :=
  ((fast_headerCodec s).prod (fast_cablesCodec s)).mono (by diag_bound s)

abbrev starCodec : Codec (Host.Star s) := pi (fun _ => Host.stateCodec s)
abbrev View := Header s × Host.Star s × (Dir → Host.Star s)
abbrev viewCodec : Codec (View s) :=
  (headerCodec s).prod ((starCodec s).prod (pi fun _ => starCodec s))

theorem fast_star : (starCodec s).Fast w (s.B (peak-gap/50)) :=
  (Fast.pi fun _ => Host.fast_state s w).mono (by
    rw [show Nat.card (Host.Dir s) = s.L + 1 by simp [Host.Dir]]
    diag_bound s)

theorem fast_view : (viewCodec s).Fast w (s.B (peak-gap/60)) :=
  ((fast_headerCodec s).prod ((fast_star s).prod (Fast.pi fun _ => fast_star s))).mono
    (by simp only [Dir, Nat.card_fin]; diag_bound s)

theorem length_ok : 2 * (starCodec s).len ≤ s.n := by
  diag_bound s [(fast_star s (w := 0)).len_le]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
