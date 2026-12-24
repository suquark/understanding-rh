import RH.Bounds.PrimePowers.Readout.BinomialRowsInstall
import RH.Digits.Arithmetic.Quotient

/-! The auxiliary rows supply residues. Every output stays in the
specified range, so all its bits together determine the integer. -/
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
namespace UniformDigits.BinomialRead.Rows
variable {ι L : Type} [Fintype ι] (A : ι → Intervals) (n w : ℕ)

private lemma same_bit {a b : ℤ} {e : ℕ} (j : Fin e)
    (hab : a % 2^e = b % 2^e) : (digit a j.val : ZMod 2) = digit b j.val := by
  have same (k : ℕ) (hk : k ≤ e) : a % 2^k = b % 2^k := by
    rw [← Int.emod_emod_of_dvd a (pow_dvd_pow (2:ℤ) hk), hab,
        Int.emod_emod_of_dvd b (pow_dvd_pow (2:ℤ) hk)]
  have h := same (j.val+1) j.isLt
  rw [remainder_split (by decide : (0:ℤ)<2),remainder_split (by decide : (0:ℤ)<2),
    same j.val j.isLt.le,add_right_inj,pow_one] at h
  rw [digit_mod,digit_mod,mul_left_cancel₀ (by positivity) h]

theorem targets (x : ι → L → ℤ) (y : Fin n → L → ℤ)
    (bound : ∀ r l, 0 ≤ y r l ∧ y r l < 2^w) :
    bits A n w x y =
      (View.join fun i => View.copy ((A i).V • axis) (fun l => x i l % 2^(A i).e)) ⊔
      View.copy outputSite (fun l r => y r l) := by
  apply View.ext
  intro s a b
  constructor
  · intro h
    constructor
    · intro i hi
      subst s
      exact all_low (V:=bits A n w x y) (v:=(A i).V • axis) (x i) (A i).e
        (fun j _ _ e => e (.inl ⟨i,j⟩) rfl) h
    · intro hs
      subst s
      funext r
      have e := all_low (V:=bits A n w x y) (v:=outputSite) (y r) w
        (fun j _ _ e => e (.inr (r,j)) rfl) h
      dsimp only at e
      rwa [Int.emod_eq_of_lt (bound r a).1 (bound r a).2,
           Int.emod_eq_of_lt (bound r b).1 (bound r b).2] at e
  · intro h i hi
    rcases i with ⟨i,j⟩|⟨r,j⟩
    · exact same_bit j (h.1 i hi)
    · exact congrArg (fun z => (digit z j.val : ZMod 2)) (congrFun (h.2 hi) r)

end UniformDigits.BinomialRead.Rows
end
