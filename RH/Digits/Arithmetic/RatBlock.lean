import RH.Digits.Arithmetic.RatIntegerLine
import RH.Digits.Recovery.Circuits.Foundation
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField Real

noncomputable section

private def modRat (n : ℕ) : 𝓞 ℚ →+* ZMod n :=
  (Int.castRingHom (ZMod n)).comp Rat.integerIndex.toRingHom

private theorem modRat_ker (n : ℕ) :
    RingHom.ker (modRat n) = Ideal.span ({(n : 𝓞 ℚ)} : Set (𝓞 ℚ)) := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  change (Rat.integerIndex x : ZMod n) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,← map_dvd_iff Rat.integerIndex
    (a:=(n : 𝓞 ℚ)),map_natCast]

/-- The ordinary digit prime uses least nonnegative residues. The
generator prescribed at depth j is q^j itself. -/
structure NaturalDigits (Q : DigitPrime ℚ) : Prop where
  rep : ∀ j z, (Q.rep j z).val.num = (z.val:ℤ)
  beta : ∀ j, (Q.β j).val.num = ((Q.q^j:ℕ):ℤ)

theorem NaturalDigits.pad {Q : DigitPrime ℚ} (h : NaturalDigits Q) (z : ZMod Q.q) :
    (Q.repOne z).val.num = (z.val:ℤ) := by
  rw [DigitPrime.repOne,h.rep]
  have e := ZMod.ringEquivCongr_val (pow_one Q.q)
    ((ZMod.ringEquivCongr (pow_one Q.q)).symm z)
  rw [RingEquiv.apply_symm_apply] at e
  exact congrArg Nat.cast e.symm

theorem rat_digit_named (q : ℕ) (hq : Nat.Prime q) :
    ∃ Q : DigitPrime ℚ, Q.q = q ∧ Q.h = 1 ∧ Q.C = 1 ∧
      NaturalDigits Q := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hgen (j : ℕ) : Ideal.span ({((q^j:ℕ):𝓞 ℚ)} : Set (𝓞 ℚ)) =
      RingHom.ker (modRat (q^1)) ^ j := by
    rw [modRat_ker, pow_one, Ideal.span_singleton_pow, Nat.cast_pow]
  have hsize (j : ℕ) : exp (j * digitCost ℚ q) = ((q^j:ℕ) : ℝ) := by
    rw [digitCost,Module.finrank_self,Nat.cast_one,div_one,exp_nat_mul,
      exp_log (by exact_mod_cast hq.pos : 0 < (q:ℝ)),Nat.cast_pow]
  have hw (j n : ℕ) (hn : n ≤ q ^ j) : WidthLE (n:𝓞 ℚ) (j * digitCost ℚ q + 1) := by
    intro σ
    rw [map_natCast,Complex.norm_natCast]
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
    rw [hsize]
    exact_mod_cast hn
  refine ⟨{
    q := q
    prime_q := hq
    β := fun j => ((q^j:ℕ):𝓞 ℚ)
    β_zero := by simp
    h := 1
    h_pos := Nat.one_pos
    cover_β := fun j => (hgen j).symm.le
    large_β := fun j hj => by
      rw [← Ideal.span_singleton_le_iff_mem, hgen]
      exact (Ideal.pow_le_pow_right hj).trans_eq (pow_one _)
    red := fun j => modRat (q^j)
    ker_red := fun j => (modRat_ker _).trans (hgen j)
    rep := fun _ x => x.val
    red_rep := fun j x => (map_natCast _ _).trans (ZMod.natCast_zmod_val x)
    C := 1
    C_pos := zero_lt_one
    width_rep' := fun j x => hw j x.val (ZMod.val_lt x).le
    width_step' := fun j => hw j _ (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
    width_α' := by simpa using hw 1 q (by simp)
    width_β' := fun j => hw j _ le_rfl
    β_lower' := fun j σ => by
      rw [map_natCast,Complex.norm_natCast,←hsize]
      exact exp_le_exp.mpr (sub_le_self _ zero_le_one)
  },rfl,rfl,rfl,?_⟩
  exact ⟨fun _ z => map_natCast Rat.integerIndex z.val,
    fun j => map_natCast Rat.integerIndex (q^j)⟩

theorem rat_height_named :
    ∃ Q : DigitPrime ℚ, Q.q = 1000003 ∧ Q.h = 1 ∧ Q.C = 1 ∧
      Resonance.Initial.height Q ≤ (43:ℕ) ∧
      NaturalDigits Q := by
  obtain ⟨Q,hQ,hh,hC,hr⟩ := rat_digit_named 1000003 (by norm_num)
  refine ⟨Q,hQ,hh,hC,?_,hr⟩
  have hl := Real.log_le_log (by norm_num) (show (1000003:ℝ) ≤ 2^20 by norm_num)
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold Resonance.Initial.height DigitPrime.c digitCost
  rw [hC,hQ,Module.finrank_self]
  push_cast
  rw [div_one]
  linarith only [hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
