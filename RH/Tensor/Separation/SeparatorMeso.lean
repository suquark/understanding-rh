module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.MesoSpec
public import RH.Tensor.Separation.SeparatorGraded
import RH.Tensor.Separation.SeparatorFast
import RH.Tactics.Diagonal

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 32*Q ≤ 2 ^ b.fuel 0)
    (time : t ≤ b.fuel 0) (pos : 0 < t) (k) (fuel : b.fuel 32 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k (key pos) ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact ((Codec.Easy.id (alphabet M t)).apply ⟨t-1,by omega⟩).fst.fst
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' time).test.mono fuel

variable (s : Scale)

abbrev base := (10:ℕ)^24

/-- Let one unit of scale absorb the fixed factor in the quadratic budget. -/
def index (n : ℕ) := (base+1)*2^n - 1

omit [Numeric] in
theorem index_succ (n : ℕ) : index (n+1) = 1 + (index n + index n) := by
  have h : 0 < (base + 1)*2^n := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  unfold index
  rw [pow_succ, ← mul_assoc]
  omega

omit [Numeric] in
theorem base_le_index (n : ℕ) : base ≤ index n := by
  have := Nat.le_mul_of_pos_right (base + 1) (Nat.two_pow_pos n)
  unfold index
  omega

def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (index n)
  big n := (show 4096 ≤ s.B base by diag_bound s).trans (s.B_mono (base_le_index n))
  pair n := by
    have h : 4096 ≤ s.B 1 := by diag_bound s
    rw [index_succ, s.B_add, s.B_add, pow_two]
    exact Nat.mul_le_mul_right _ h

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (index 0) = _
  simp [index]

omit [Numeric] in
theorem check_cost : (budget s).fuel 32 ≤ s.B (10^34) := by
  apply s.B_mono
  unfold index base
  decide

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by diag_bound s
  have hb : 4 * Q s ≤ 2 ^ depth s := by diag_bound s
  have hK : 33 ^ (128 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by diag_bound s
  have fuel : (budget s).fuel 32 ≤ s.mesoBudget :=
    (check_cost s).trans (s.B_mono (by decide))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  have room' : 32 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  have time : 128 * depth s ≤ (budget s).fuel 0 := by rw [fuel_low]; diag_bound s
  have pos : 0 < 128 * depth s := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) s.T_pos)
  obtain ⟨fast, key, test⟩ := cheap _ room room' time pos _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ pos ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

public theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
