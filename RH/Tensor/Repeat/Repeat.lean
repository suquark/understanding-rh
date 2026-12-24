module
public import RH.Tensor.Repeat.Sparse
public import RH.Tensor.Repeat.OneLetter
public import RH.Tensor.Repeat.Rate
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks
open Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]

omit [DecidableEq I] [Nonempty I] in
private lemma l1 {A L : ℕ} (hd : Fintype.card I ≤ 2^(A*L))
    (Y : I → ℤ) (hy : ∀ i, |Y i| ≤ 2^(A*L)) :
    size Y ≤ (↑(2^(2*A*L) : ℕ) : ℤ) := by
  unfold size
  have h : ∑ i, |Y i| ≤ ∑ _ : I, (2:ℤ)^(A*L) := sum_le_sum fun i _ => hy i
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  refine h.trans ?_
  rw [show 2*A*L = A*L + A*L by ring, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)

def large (A c e : ℕ) := (8*A*e)*(c+2*A+1)+A+2

/-- A single successful test for integer columns at the larger height works
at every multiple, allowing only the sparse coordinate substitutions shown. -/
theorem repeat_products (A c e L : ℕ) (hA : 0 < A) (he : 0 < e) (hL : 0 < L)
    (X : I → ℤ) (Y : J → I → ℤ) (hd : Fintype.card I ≤ 2^(A*L))
    (hy : ∀ j i, |Y j i| ≤ 2^(A*L)) (hm : Fintype.card J ^ (4*e) ≤ 2^L)
    (test : ∀ f : I → ℤ, (∀ i, |f i| ≤ 2^(large A c e * L)) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    ∃ W : Finset ((K → I) → ℤ), W.card ^ e ≤ 2^(Fintype.card K * L) ∧
      (∀ w ∈ W, allowed Y (Fintype.card K / (8*A*e)) w) ∧
      ∀ f : (K → I) → ℤ, (∀ i, |f i| ≤ 2^(c*Fintype.card K*L)) →
        (∀ w ∈ W, f ⬝ᵥ w = 0) → f ⬝ᵥ word (fun _ => X) = 0 := by
  classical
  by_cases hx : X = 0
  · subst X
    exact ⟨∅,by simp [ne_of_gt he],by simp,fun f _ _ => zero_letter f⟩
  have hh : 1 ≤ (2:ℤ) ^ (large A c e * L) := one_le_pow₀ (by decide)
  obtain ⟨j,i,hij⟩ := has_supply hh hx test
  let _ : Nonempty J := ⟨j⟩
  by_cases hs : Fintype.card J ≤ 1
  · let _ : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hs
    let w := word (fun _ : K => Y j)
    refine ⟨{w}, by simp; exact Nat.one_le_pow _ _ (by decide),?_,?_⟩
    · intro v hv
      have hv' := mem_singleton.mp hv
      refine ⟨∅,by simp,fun _ => i,fun _ => j,?_⟩
      rw [hv']
      unfold mix w
      simp [Function.comp]
    · intro f _ hf
      have hY (z : I) : |Y j z| ≤ 2^(large A c e * L) := by
        apply (hy j z).trans
        apply pow_le_pow_right₀ (by decide)
        exact Nat.mul_le_mul_right L (by unfold large; omega)
      exact one_letter j i hij hY test f (hf w (mem_singleton_self _))
  have hlong : 4*e ≤ L := by
    have h2 : 2 ≤ Fintype.card J := by omega
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
      ((Nat.pow_le_pow_left h2 (4*e)).trans hm)
  let q := Fintype.card K / (8*A*e)
  refine ⟨products K Y q, (Nat.pow_le_pow_left (card_products (K:=K) Y q) e).trans
    (rate_card hlong hd hm _), fun w hw => (mem_products Y q w).mp hw, ?_⟩
  intro f hf hvan
  let h := 2 ^ (large A c e * L)
  have h2 : 2 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ large A c e * L from Nat.succ_le_of_lt (by unfold large; positivity))
  apply sparse (q:=q) (B:=2^(2*A*L)) (D:=2^(c*Fintype.card K*L))
    (F:=2^((8*A*e)*(c+2*A+1)*L)) h2 (by exact Nat.one_le_pow _ _ (by decide))
    (rate_slack hL hd) (rate_loss (by positivity) hL) X Y (fun y => l1 hd _ (hy y)) _ f
  · intro t; exact_mod_cast hf t
  · exact fun s hq z y => hvan _ ((mem_products Y q _).mpr ⟨s,hq,z,y,rfl⟩)
  · intro g hg
    apply test
    intro x
    simpa [h] using (hg x).le

end TensorBlocks
