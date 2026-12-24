import RH.Bounds.PrimePowers.Sensors.BinarySensor
import RH.Primes.Bands.BinaryIntervals
import RH.Bounds.PrimePowers.Sector.BinaryExchangeBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! For [A,B] set S = (A+B)/2 and r = (B-A)/8. The tent
is x/2 - (S/r)|x-S|. Its two endpoints at S±r have negative
height. It stays above 3x/8 in the interval of radius r/12. -/

noncomputable section
namespace Disk.Binary.Sensor
open Real NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes
open scoped Classical

variable {J t : ℕ} {L core B : Band}

theorem center_pos (a : Piece B) : 0 < center a := by
  unfold center
  linarith only [B.pos _ a.property,B.lt _ a.property]

theorem beta_pos (a : Piece B) : 0 < β a := by
  have p := B.pos _ a.property
  have q := B.lt _ a.property
  exact div_pos (by linarith only [q]) (by linarith only [p,q])

theorem beta_lt (a : Piece B) : β a < 1/4 := by
  have p := B.pos _ a.property
  have q := B.lt _ a.property
  exact (div_lt_iff₀ (by linarith only [p,q])).mpr (by linarith only [p])

theorem center_beta (a : Piece B) : center a * β a = (a.val.2-a.val.1)/8 := by
  have p := B.pos _ a.property
  have q := B.lt _ a.property
  have u : 0 < a.val.2+a.val.1 := by linarith only [p,q]
  unfold center β
  field_simp
  ring

theorem beta_le (a : Piece B) : β a ≤ 1/3 := by
  linarith only [beta_lt a]

theorem inside (a : Piece B) : a.val.1 < lo a ∧ hi a < a.val.2 := by
  have hc : 2*center a = a.val.1+a.val.2 := by unfold center; ring
  unfold lo hi
  constructor <;> linarith only [center_beta a,hc,B.lt _ a.property]

theorem half_le_lo (a : Piece B) : center a / 2 ≤ lo a := by
  unfold lo
  linarith only [mul_le_mul_of_nonneg_left (beta_le a) (center_pos a).le,center_pos a]

theorem span_le (a : Piece B) : hi a - lo a ≤ lo a := by
  unfold lo hi
  linarith only [mul_le_mul_of_nonneg_left (beta_le a) (center_pos a).le]

theorem keep_inside (a : Piece B) : lo a < keepL a ∧ keepL a < keepR a ∧ keepR a < hi a := by
  unfold keepL keepR lo hi
  refine ⟨?_,?_,?_⟩ <;> linarith only [mul_pos (center_pos a) (beta_pos a)]

def first (a : Piece B) : Tent :=
  Tent.near (by norm_num : (0:ℝ) < 1/2)
    (show (1:ℝ)/2 < 1/β a from (lt_div_iff₀ (beta_pos a)).mpr (by linarith only [beta_le a]))
    (center_pos a)

theorem first_top (a : Piece B) (x : ℝ) : (first a).W x ≤ 1/2*x := by
  rw [first,Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_nonneg (by norm_num) (beta_pos a).le) (abs_nonneg _))

theorem first_window (h : Initial J t L core B) (a : Piece B) :
    (first a).Window (lo a) (hi a) ((b t:ℝ)/X J t) := by
  have c := center_pos a
  have d := beta_pos a
  have e := mul_pos c d
  have ll : lo a < center a := by unfold lo; linarith only [e]
  have rr : center a < hi a := by unfold hi; linarith only [e]
  unfold first
  refine ⟨(half_pos c).trans_le (half_le_lo a), ll.trans rr,?_,
    Tent.near_left _ _ _ ll, ?_,fun x => (Tent.near_peak _ _ _ x).trans ?_⟩
  · rw [Tent.f_near,show 1/β a*(lo a-center a) = -center a by
        unfold lo; field_simp; ring]
    linarith only [ll,c]
  · rw [Tent.g_near,show 1/β a*(hi a-center a) = center a by
        unfold hi; field_simp; ring]
    unfold hi
    linarith only [mul_le_mul_of_nonneg_left (beta_le a) c.le,c]
  · linarith only [rr,(h.range a).2]

theorem first_back_strong (a : Piece B) {x : ℝ} (hx : x ∈ Set.Icc (keepL a) (keepR a)) :
    13/32*x ≤ (first a).W x := by
  have c := center_pos a
  have d := beta_pos a
  have h1 := hx.1
  have h2 := hx.2
  unfold keepL at h1
  unfold keepR at h2
  have small : |x-center a| ≤ center a*β a/12 := by
    rw [abs_le]
    constructor <;> linarith only [h1,h2]
  have loss := mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 1 / β a)
  rw [show 1/β a*(center a*β a/12) = center a/12 by field_simp] at loss
  rw [first,Tent.W_near]
  linarith only [loss,h1,c,mul_le_mul_of_nonneg_left (beta_le a) c.le]

theorem first_back (a : Piece B) {x : ℝ} (hx : x ∈ Set.Icc (keepL a) (keepR a)) :
    3/8*x ≤ (first a).W x := by
  have hpos := (half_pos (center_pos a)).trans_le
    ((half_le_lo a).trans ((keep_inside a).1.le.trans hx.1))
  linarith only [hpos,first_back_strong a hx]

end Disk.Binary.Sensor
end
