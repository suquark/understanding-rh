import RH.Digits.Assembly.WholeBase
import Mathlib.Tactic.Abel

/-! Sum the congruences of the individual pairs before taking the
signed Euclidean quotient. The output agrees with the low bits of
the sum of the first shares, including when the dividend is negative. -/
namespace UniformDigits.Whole
open BinaryCompute

variable (v : Params) (n : ℕ)

theorem parts_cast (i : Index v) (l : Fin n) (b : Block v n i) :
    ((uMinus v n i l b + uPlus v n i l b : ℤ) : ZMod (2^v.N)) =
      (z v n i l b.1 : ZMod (2^v.N)) := by
  rw [Int.cast_add, uMinus, uPlus, Int.cast_natCast, Int.cast_natCast,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  exact add_sub_cancel _ _

private theorem mod_of_cast (a b : ℤ)
    (h : (a : ZMod (2^v.N)) = (b : ZMod (2^v.N))) : a % 2^v.N = b % 2^v.N := by
  have e := congrArg (fun r : ZMod (2^v.N) => (r.val : ℤ)) h
  rwa [ZMod.val_intCast, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat] at e

theorem parts_eq (i : Index v) (l : Fin n) (b : Block v n i) :
    (uMinus v n i l b + uPlus v n i l b) % 2^v.N = z v n i l b.1 % 2^v.N :=
  mod_of_cast v _ _ (parts_cast v n i l b)

theorem dividend_mod (l : Fin n) (e : Assign v n) :
    dividend v n l e % 2^v.N = U v n l e := by
  unfold U dividend V
  apply mod_of_cast
  rw [Int.cast_sub, show (2:ℤ)^v.N = ↑((2:ℕ)^v.N) by norm_cast, ZMod.intCast_mod,
    sub_eq_iff_eq_add, ← Int.cast_add, ← Finset.sum_add_distrib, Z, Int.cast_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => (parts_cast v n i l (e i)).symm

theorem y_eq (l : Fin n) (e : Assign v n) :
    y v n l e = Z v n l (old v n e) - V v n l e - 2^(v.m+v.a) * k v n l e := by
  have hw : (2:ℤ)^(v.m+v.a) ∣ 2^v.N := pow_dvd_pow _ (by have := v.budget; omega)
  rw [y, ← dividend_mod, Int.emod_emod_of_dvd _ hw]
  exact Int.emod_def _ _

theorem decode_U (l : Fin n) (e : Assign v n) :
    U v n l e = (2^(v.m+v.a) * k v n l e + y v n l e) % 2^v.N := by
  rw [y_eq, add_sub_cancel]
  exact (dividend_mod v n l e).symm

end UniformDigits.Whole
