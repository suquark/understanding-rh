module
public import RH.Bounds.PrimePowers.Readout.Box
import RH.Digits.Arithmetic.Basic
public import RH.Digits.Arithmetic.Box

/-! Computable signed integer intervals for rational interpolation. -/
@[expose] public section
open NumberField Real
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

namespace DigitInterval

def embed : ℤ ↪ 𝓞 ℚ where
  toFun a := ⟨(a:ℚ),show IsIntegral ℤ (a:ℚ) by exact isIntegral_intCast a⟩
  inj' a b e := Int.cast_injective (α:=ℚ) (congrArg Subtype.val e)

def table (a b : ℤ) := (Finset.Ico a b).map embed

theorem exact_table (a b : ℤ) : table a b = ratSegment a b := by
  have e : embed = Rat.integerIndex.symm.toEmbedding := by
    ext z
    change (z:ℚ) = ((z:𝓞 ℚ):ℚ)
    simp
  ext t
  simp [table,e,mem_ratSegment]

theorem card (a b : ℤ) : (table a b).card = (b-a).toNat := by
  rw [exact_table,card_ratSegment]

theorem mem {x : 𝓞 ℚ} {a b : ℤ} : x ∈ table a b ↔
    a ≤ Rat.integerIndex x ∧ Rat.integerIndex x < b := by
  rw [exact_table,mem_ratSegment]
lemma inject_table {n p : ℕ} (hp : n ≤ p) (ρ : 𝓞 ℚ →+* ZMod p) :
    Function.Injective fun z : table 0 n => ρ z := by
  have read (z : table 0 n) : ((ρ z).val : ℤ) = Rat.integerIndex z := by
    obtain ⟨l,u⟩ := mem.mp z.property
    let a := Rat.integerIndex z
    have e : (a.toNat : 𝓞 ℚ) = z :=
      Rat.integerIndex.injective (by simp [a, Int.toNat_of_nonneg l])
    change _ = a
    conv_lhs => rw [← e,map_natCast,ZMod.val_natCast_of_lt (show a.toNat < p by dsimp [a]; omega)]
    exact Int.toNat_of_nonneg l
  intro x y eq
  apply Subtype.ext
  apply Rat.integerIndex.injective
  rw [←read x, ←read y, show ρ x = ρ y from eq]

lemma room (m : ℕ) (hm : 5 ≤ m) : m*m < 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem large (Q : DigitPrime ℚ) (hq : 8 ≤ log Q.q) : 4 ≤ Q.q := by
  have h : (4:ℝ) ≤ Q.q := by
    linarith [log_le_sub_one_of_pos (Nat.cast_pos.mpr Q.q_pos : (0:ℝ) < Q.q)]
  exact_mod_cast h

end DigitInterval

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
