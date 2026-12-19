module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Basic
public import RH.Finite.Growth

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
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

theorem type_budget (D : ℕ) (I : Type) [Finite I] (k : ℕ) (hk : 0 < k) :
    let n := polyLength D (Nat.card I) k
    (k:ℝ) * bits (I → Fin (n*D+1)) ≤ n := by
  classical
  let := Fintype.ofFinite I
  intro n
  rw [← le_div_iff₀' (by positivity : (0:ℝ)<k), div_eq_mul_inv,mul_comm (n:ℝ),← one_div,bits_le_iff,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← Nat.card_eq_fintype_card]
  exact poly_at D hk (n:=n) le_rfl

/-- Evaluate a single tensor power to certify k times the price gap. -/
theorem comparison_at {x y w : ℝ} (hw : 0 ≤ w) (D : ℕ) (I : Type) [Finite I] {k : ℕ} (hk : 0 < k)
    (h : let n := polyLength D (Nat.card I) k
         (n:ℝ)*y ≤ n*x + w * bits (I → Fin (n*D+1))) :
    (k:ℝ)*(y-x) ≤ w := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (polyLength_pos D (Nat.card I) k) : (0:ℝ) < _)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left (type_budget D I k hk) hw]

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

end OAI.NumberTheory.Transcendence.Tensor
