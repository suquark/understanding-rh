-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Station.TrialSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.Watch
open ExactPrice
variable {K : Type} [Field K] (Z : Kit K)
open Certified.RationalRead.LocalBound.FiniteDemand

/-- Round down so nonnegative prices can only decrease on the right. -/
private def lower (a : ℝ) (n : ℕ) : ℚ := ⌊a*((n:ℝ)+1)⌋₊ / ((n:ℚ)+1)

private lemma below {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (lower a n:ℝ) ≤ a := by
  unfold lower
  push_cast
  exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

private lemma approaches {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => (lower a n : ℝ)) atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ε_zero
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (below ha n)),
    sub_le_iff_le_add',lower,ε]
  push_cast
  rw [←add_div]
  exact (le_div_iff₀ (by positivity)).mpr (Nat.lt_floor_add_one _).le

theorem trial_blend {J : Type} [Nonempty J] (x : Obj K J) (f g : J → Plane)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) (he : 0 < ε) :
    ∀ᶠ p in trial Z, natPage p (Obj.map (a • f + b • g) x) ≤
      a * natPage p (Obj.map f x) + b * natPage p (Obj.map g x) + ε := by
  let F := a • f + b • g
  let U n := (lower a n:ℝ) • f + (lower b n:ℝ) • g
  have close : ∀ᶠ n in atTop, ∀ᶠ p in trial Z, natPage p (Obj.map F x) ≤
      natPage p (Obj.map (U n) x) + ε := by
    by_cases nz : x = 0
    · simp [nz,he.le]
    obtain ⟨r,rfl⟩ := x.exists_rep
    have lim (i) : Tendsto (fun n => dist (F i) (U n i)) atTop (𝓝 0) := by
      have e := ((approaches ha).smul_const (f i)).add ((approaches hb).smul_const (g i))
      simpa only [F,U,Pi.add_apply,Pi.smul_apply,dist_self] using
        (tendsto_const_nhds (x:=F i)).dist e
    obtain ⟨q,fee,e⟩ := motion r.lay (fun _ => F) U lim he
    filter_upwards [e] with n hn
    filter_upwards [trial_carry Z r.lay r.val (Raw.obj_ne.mp nz) F (U n) q hn] with p h
    exact h.trans (add_le_add_right fee _)
  obtain ⟨n,hn⟩ := close.exists
  have nn (t : ℝ) : 0 ≤ lower t n := by unfold lower; positivity
  have sub : lower a n + lower b n ≤ 1 := by
    exact_mod_cast (add_le_add (below ha n) (below hb n)).trans hs
  filter_upwards [hn,trial_ask Z (.linear x f g (nn a) (nn b) sub),trial_nn Z] with p near h pos
  rw [ExactPrice.Test.le_ok,sub_nonpos] at h
  have live (z) : 0 ≤ natPage p z := mul_nonneg (pos _) (log_nonneg (by norm_num))
  refine near.trans (add_le_add_left (h.trans ?_) _)
  exact add_le_add (mul_le_mul_of_nonneg_right (below ha n) (live _))
    (mul_le_mul_of_nonneg_right (below hb n) (live _))

end Certified.Watch
end
