module
public import Supplement.Counting.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X Y : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {n m c e : ℕ}

private lemma pad_cost (p q : ℕ) (hp : p^(2*e) ≤ 2^n) (hq : q^(2*e) ≤ 2^n) :
    (p*q)^e ≤ 2^(n+m) := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (show 2 ≠ 0 by decide)).mp
  rw [← pow_mul, Nat.mul_comm e, mul_pow]
  apply (Nat.mul_le_mul hp hq).trans
  rw [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma pass_pad [Fintype Y] [DecidableEq Y] (v : Y → K) (a : Y → K)
    (nz : ∀ y, a y ≠ 0) {W : Finset (X → K)} (p : Pass n (2*c) (2*e) u W)
    (hm : m ≤ n) (cost : Fintype.card Y ^ (2*e) ≤ 2^n) :
    Pass (n+m) c e (tmul u v)
      ((W ×ˢ univ).image fun z => tmul z.1 (Pi.single z.2 (a z.2))) := by
  refine ⟨(Nat.pow_le_pow_left card_image_le e).trans ?_,?_⟩
  · rw [card_product,card_univ]
    exact pad_cost _ _ p.1 cost
  intro f hf van
  have bound : ((c*(n+m):ℕ):ℝ) ≤ (((2*c)*n:ℕ):ℝ) := by
    exact Nat.cast_le.mpr (by nlinarith)
  have hy (y : Y) : (fun x => f (x,y)) ⬝ᵥ u = 0 := by
    apply p.2 _ fun x => (hf (x,y)).mono bound
    intro w hw
    have he : f ⬝ᵥ tmul w (Pi.single y (a y)) =
        ((fun x => f (x,y)) ⬝ᵥ w) * a y := by
      unfold dotProduct
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single y]
      · simp [mul_assoc]
      · intro z _ hz; simp [hz]
      · simp
    have h := van _ (mem_image_of_mem (fun z => tmul z.1 (Pi.single z.2 (a z.2)))
      (show (w,y) ∈ W ×ˢ univ from mem_product.mpr ⟨hw,mem_univ y⟩))
    rw [he] at h
    exact (mul_eq_zero.mp h).resolve_right (nz y)
  unfold dotProduct
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_eq_zero
  intro y _
  have h := congrArg (fun z => z * v y) (hy y)
  simpa only [tmul_apply,dotProduct,sum_mul,mul_assoc,zero_mul] using h

def split (X : Type) (n m : ℕ) : (Fin (n+m) → X) ≃ ((Fin n → X) × (Fin m → X)) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma At.pad (h : At V L u (2*c) (2*e) n) (live : Live V) (hm : m ≤ n)
    (cost : Fintype.card (Fin m → X) ^ (2*e) ≤ 2^n) :
    At V L u c e (n+m) := by
  obtain ⟨W,p,im⟩ := h
  choose a nz ia using ImageAt.select live m (pl L m)
  let g := split X n m
  have localg : (pl L (n+m)).Local ((pl L n).prod (pl L m)) g := by
    intro s x y hx
    exact ⟨fun i => hx (finSumFinEquiv (.inl i)), fun j => hx (finSumFinEquiv (.inr j))⟩
  have re : tmul (tpow u n) (tpow u m) ∘ g = tpow u (n+m) := by
    funext x
    have e := Fintype.prod_equiv (finSumFinEquiv (m:=n) (n:=m))
      (fun q => u (x (finSumFinEquiv q))) (fun t => u (x t)) (fun _ => rfl)
    rw [Fintype.prod_sum_type] at e
    exact e
  have H := (pass_pad (tpow u m) a nz p hm cost).pull g
  rw [re] at H
  refine ⟨_,H,?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨w,i⟩,hwi,rfl⟩ := mem_image.mp ht
  exact ((im w (mem_product.mp hwi).1).prod (ia i)).pull localg

end TensorBlocks
