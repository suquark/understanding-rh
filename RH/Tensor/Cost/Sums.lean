module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Basic
public import RH.Finite.Growth

/-!
# Permuting coordinates of two words of the same type

Used for local masks in the ordinary height argument. The power estimate
controls the size of auxiliary indices in the tensor comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

theorem poly_at (D : ℕ) {d n k : ℕ} (hk : 0 < k) (hn : polyLength D d k ≤ n) :
    (↑(n*D+1 : ℕ) : ℝ)^d ≤ (2:ℝ)^(1/(k:ℝ)*n) := by
  have b := ((firstPower_le (p:=1) one_pos).mp hn).2
  rw [one_mul] at b
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').mp
  rw [← pow_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show 1/(k:ℝ)*n*k = n by field_simp,Real.rpow_natCast]
  exact_mod_cast b

end OAI.NumberTheory.Transcendence.Tensor
