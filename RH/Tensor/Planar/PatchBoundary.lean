module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Repeat.Products
public import RH.Tensor.Planar.PatchStraighten

/-! The four corners are used only to prove a bounded test on the
full exposed boundary. The coefficients below are chosen after that proof. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Finset

/-- One integer division on the boundary. The test height includes
the two powers of q. Each endpoint coefficient has at most M+1 bits. -/
theorem boundary_division {X I : Type} [Fintype X] [Fintype I]
    {w b l M : ℕ} (hl : M < l) (pay : 2*b+w+2 ≤ M) (dim : Fintype.card X ≤ 2^b)
    (count : Fintype.card I ≤ 2^w) (A : X → ℤ) (Y : I → X → ℤ)
    (hA : ∀ x, |A x| ≤ 2^b) (hY : ∀ i, ∑ x, |Y i x| ≤ 2^b)
    (test : ∀ f : X → ℤ, (∀ x, |f x| ≤ 2^(2*l)) →
      (∀ i, ∑ x, f x * Y i x = 0) → ∑ x, f x * A x = 0) :
    ∃ (c : I → ℤ) (Z R : X → ℤ),
      (∀ i, 0 ≤ c i ∧ c i < 2^(2*l)) ∧
      (∀ x, |Z x| ≤ 2^M) ∧ (∀ x, |R x| ≤ 2^M) ∧
      ∀ x, 2^l * A x = ∑ i, c i * Y i x + 2^(2*l) * Z x + R x := by
  let h : ℕ := 2^(2*l-b)
  let S : ℕ := 2^b
  have hh : 2 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ 2*l-b by omega)
  have hs : 0 < S := by unfold S; positivity
  have q : ((h*S:ℕ):ℤ) = 2^(2*l) := by
    unfold h S
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
    norm_cast
  have van (f : X → ℤ) (hf : ∀ x, |f x| < (h:ℤ)) :
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ A = 0 := by
    apply test
    intro x
    refine (hf x).le.trans ?_
    rw [←q,Nat.cast_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs)
  obtain ⟨c,Z,R,bound,eq,small,_⟩ := TensorBlocks.finite_lift h S hh hs A Y
    (by simpa [S] using hY) van (2^l)
  rw [q] at bound eq
  have remainder (x : X) : |R x| ≤ 2^(2*b) := by
    have h1 := (single_le_sum (f:=fun i => |R i|) (fun _ _ => abs_nonneg _)
      (mem_univ x)).trans small
    apply h1.trans
    rw [two_mul,pow_add]
    unfold S
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast dim) (by positivity)
  refine ⟨c,Z,R,bound,?_,fun x => (remainder x).trans (pow_le_pow_right₀ (by decide) (by omega)),eq⟩
  intro x
  have sum : |∑ i, c i * Y i x| ≤ 2^(2*l+b+w) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g:=fun _ => (2:ℤ)^(2*l+b)) ?_).trans ?_
    · intro i _
      rw [abs_mul,abs_of_nonneg (bound i).1,pow_add]
      exact mul_le_mul (bound i).2.le
        ((single_le_sum (f:=fun j => |Y i j|) (fun _ _ => abs_nonneg _) (mem_univ x)).trans (hY i))
        (abs_nonneg _) (by positivity)
    · rw [sum_const,card_univ,nsmul_eq_mul,pow_add (2:ℤ) (2*l+b) w,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by positivity)
  have orig : |(2:ℤ)^l*A x| ≤ 2^(2*l+b+w) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^l)]
    exact (mul_le_mul_of_nonneg_left (hA x) (by positivity : (0:ℤ) ≤ 2^l)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by omega))
  have tiny := (remainder x).trans (show (2:ℤ)^(2*b) ≤ 2^(2*l+b+w) from
    pow_le_pow_right₀ (by decide) (by omega))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^(2*l))
  have absz : |(2:ℤ)^(2*l)*Z x| = 2^(2*l) * |Z x| := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^(2*l))]
  rw [← absz,← pow_add]
  apply le_trans _ (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ))
    (show 2*l+b+w+1+1 ≤ 2*l+M by omega))
  rw [pow_succ,pow_succ (2:ℤ) (2*l+b+w)]
  have := eq x
  rw [abs_le] at sum orig tiny ⊢
  omega

/-- A nonnegative coefficient is a sum indexed by its occupied bit positions. -/
lemma positions (n : ℕ) (a : ℤ) (lo : 0 ≤ a) (hi : a < 2^n) :
    ∃ I : Finset ℕ, I.card ≤ n ∧ (∀ i ∈ I, i < n) ∧ a = ∑ i ∈ I, (2:ℤ)^i := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at hi
    exact ⟨∅,by simp,by simp,by simp; omega⟩
  | succ n ih =>
    rw [pow_succ] at hi
    by_cases h : a < 2^n
    · obtain ⟨I,c,b,e⟩ := ih a lo h
      exact ⟨I,by omega,fun i m => (b i m).trans (Nat.lt_succ_self _),e⟩
    obtain ⟨I,c,b,e⟩ := ih (a-2^n) (by omega) (by omega)
    have ne : n ∉ I := fun hn => (Nat.lt_irrefl n) (b n hn)
    refine ⟨insert n I,by rw [card_insert_of_notMem ne];omega,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|m
      · exact Nat.lt_succ_self _
      exact (b i m).trans (Nat.lt_succ_self _)
    rw [sum_insert ne]; omega


/-- Splitting all c_i into binary digits changes only the exponents
on the narrow pieces. Each nonzero digit gives one copy. -/
theorem narrow_terms {w b K L s : ℕ} {I : Type} [Fintype I]
    (t : I → Piece s) (small : ∀ i, (t i).small w (197*w))
    (hc : Fintype.card I ≤ 2^b) (pay : 2^b*(2*L*w+1) ≤ 2^w)
    (c : I → ℤ) (bound : ∀ i, 0 ≤ c i ∧ c i < 2^(2*(L*w))) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w ∧ (∀ j, (u j).Bounds K L w ∧ (u j).onBoundary w) ∧
      ∀ x : Bdy w s, (∑ i, c i * (t i).eval (encode x) : ℤ) =
        (2:ℝ)^(L*w) * ∑ j, (u j).term x := by
  classical
  choose A num cap eq using fun i => positions _ (c i) (bound i).1 (bound i).2
  let J := Σ i, ↥(A i)
  let u (j : J) : Piece s := {t j.1 with e := j.2.val - ((L*w:ℕ):ℤ)}
  refine ⟨J, inferInstance,u,?_,?_,?_⟩
  · have one (i) : Fintype.card ↥(A i) ≤ 2*L*w+1 := by
      rw [Fintype.card_coe,mul_assoc]
      exact Nat.le_succ_of_le (num i)
    unfold J
    rw [Fintype.card_sigma]
    apply (sum_le_sum (fun i _ => one i)).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hc).trans pay
  · intro j
    have hi : (j.2.val:ℤ) < 2 * ((L:ℤ)*w) := by exact_mod_cast cap _ _ j.2.property
    have lo : 0 ≤ (j.2.val:ℤ) := by positivity
    have wide : 197*w ≤ 1000*(K+1)*w :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨⟨?_,?_,((small j.1).mono wide).1,fun _ _ => ((small j.1).mono (by omega)).1⟩,
      (small j.1).2⟩
    · simp only [u,Nat.cast_mul,neg_mul]
      omega
    · simp only [u,Nat.cast_mul,add_mul]
      omega
  intro x
  unfold J
  rw [Fintype.sum_sigma,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq,←Finset.sum_attach,Finset.sum_mul,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((2:ℤ)^j.val * (t i).eval (encode x) : ℤ):ℝ) =
    (2:ℝ)^(L*w) * ((2:ℝ)^((j.val:ℤ)-((L*w:ℕ):ℤ)) * ((t i).eval (encode x) : ℝ))
  rw [←mul_assoc,←zpow_natCast,←zpow_add₀ (by norm_num : (2:ℝ)≠0),
      add_sub_cancel, zpow_natCast]
  push_cast
  rfl


end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
