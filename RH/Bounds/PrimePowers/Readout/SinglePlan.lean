import RH.Bounds.PrimePowers.Readout.BinaryIntervals
import RH.Digits.Labels.SingleBand
import RH.Digits.Assembly.WholeLeft

/-! The row at each position and lane uses the original integer signal.
The short bands are translated cells. All other positions use one
interval and read the whole range between its two extreme dilates. -/
noncomputable section
namespace UniformDigits.Whole.End.Single
open BinaryCompute OAI.NumberTheory.ExtendedRiemannHypothesis Primes NumberField
open BinaryAngles (Idx)

variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)

private lemma steep : 2 * (32 * (v.m:ℝ)) ≤ (v.m:ℝ)^10 := by
  have h : 2 ≤ (v.m:ℝ) := by exact_mod_cast v.q_two.trans v.q_le_m
  have hp : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  rw [show 10 = 9 + 1 by decide, pow_succ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  exact (show (2:ℝ) * 32 ≤ 2^9 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h _)

def plan (i : Idx v n) : BinomialRead.Intervals where
  B := BinaryAngles.bottom (atPosition v i.1) outer
  full := by
    have hf := reg.fundamental
    rw [v.binary, Nat.cast_ofNat] at hf
    exact BinaryAngles.bottom_fundamental _ _ hf
  e := (atPosition v i.1).e
  ne := lt_min (atPosition v i.1).h_pos (Nat.mul_pos (by decide) (Nat.mul_pos v.J_pos v.t_pos))
  wide he _ hk := BinaryAngles.bottom_ratio _ _ he hk
  v := 32 * (v.m:ℝ)
  h := (v.m:ℝ)^10
  pos := mul_pos (by norm_num) (Nat.cast_pos.mpr v.m_pos)
  steep := steep v

abbrev masks := BinomialRead.inputs (plan v n reg) (End.x v n)

theorem width (i : Idx v n) (a : Assign v n) :
    WidthLE ((End.x v n i a : ℤ) : 𝓞 ℚ) (v.b:ℝ) :=
  (BinaryAngles.width (K:=ℚ) (atPosition v i.1) n i.2 (proj v n i.1 a).1).mono
    (sub_le_self _ zero_le_one)

theorem left (i : Idx v n) (k : (plan v n reg i).Key) :
    BinaryAngles.cutoff v ≤ (plan v n reg i).l k :=
  BinaryAngles.bottom_left (atPosition v i.1) outer reg.subset k.property

theorem card (i : Idx v n) : (plan v n reg i).B.card ≤ outer.card + 1 :=
  BinaryAngles.bottom_card (atPosition v i.1) outer

def rad := Real.log (1 + 1/(v.m:ℝ)^10)

theorem rad_pos : 0 < rad v := by
  have hm : 0 < (v.m:ℝ) := Nat.cast_pos.mpr v.m_pos
  exact Real.log_pos (lt_add_of_pos_right _ (by positivity))

end UniformDigits.Whole.End.Single
end
