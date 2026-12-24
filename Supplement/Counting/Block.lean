module
public import Supplement.Counting.Rational
public import Supplement.Counting.Exact
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X Y : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {n m k c e : ℕ}

def Block (V : Set (Obj K S)) (L : Layout S X) (u : X → K) (c e n : ℕ) : Prop :=
  ∃ W, Repeatable n c e (tpow u n) W ∧ ∀ w ∈ W, ImageAt V n (pl L n) w

lemma block_rate [Nonempty X] (fin : V.Finite) (live : Live V)
    (c e : ℕ) (he : 0 < e) (L : Layout S X) (u : X → K) :
    ∃ d > 0, ∀ n > 0, At V L u d (4*e) n → Block V L u c e n := by
  obtain ⟨a,b⟩ := cap_length V fin
  let A := a + Nat.clog 2 (Fintype.card X) + 1
  have hA : 0 < A := by unfold A; omega
  refine ⟨large A c e,by unfold large; omega,?_⟩
  rintro n hn ⟨W,p,im⟩
  by_cases rationals : Nonempty (ℚ ≃+* K)
  · obtain ⟨E⟩ := rationals
    have d : Fintype.card (Fin n → X) ≤ 2^(A*n) := by
      rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
      exact Nat.pow_le_pow_left ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
        (Nat.pow_le_pow_right (by decide) (show Nat.clog 2 (Fintype.card X) ≤ A by
          unfold A; omega))) _
    apply repeat_rat E live hA he hn d _ p im
    intro y hy
    exact (b _ y hy).mono (Nat.cast_le.mpr (Nat.mul_le_mul_right n (by unfold A; omega)))
  refine ⟨W,repeat_exact rationals ⟨?_,?_⟩,im⟩
  · by_cases h : W.card = 0
    · rw [h, zero_pow he.ne']; exact Nat.zero_le _
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (show e ≤ 4*e by omega)).trans p.1
  · intro f _
    exact p.2 f fun _ E => (rationals ⟨E⟩).elim

lemma Pass.pull [Fintype Y] (g : Y ≃ X) {W : Finset (X → K)} (p : Pass n c e u W) :
    Pass n c e (u ∘ g) (W.image (fun w => w ∘ g)) := by
  refine ⟨(Nat.pow_le_pow_left card_image_le e).trans p.1,?_⟩
  intro f hf vanish
  have h (w : X → K) : f ⬝ᵥ (w ∘ g) = (f ∘ g.symm) ⬝ᵥ w := by
    unfold dotProduct
    exact Fintype.sum_equiv g _ _ fun _ => by simp
  rw [h]
  exact p.2 _ (fun i => hf _) fun w hw => by rw [← h]; exact vanish _ (mem_image_of_mem _ hw)

def cut (X : Type) (k n : ℕ) : (Fin (k*n) → X) ≃ (Fin k → Fin n → X) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl X)).trans (Equiv.curry _ _ _)

lemma Block.mult (b : Block V L u c e n) (k : ℕ) (hk : 0 < k) :
    At V L u c e (k*n) := by
  obtain ⟨W,r,im⟩ := b
  obtain ⟨Z,p,hz⟩ := r k hk
  let g := cut X k n
  have localg : (pl L (k*n)).Local (pl (pl L n) k) g := by
    intro s x y h i j
    exact h (finProdFinEquiv (i,j))
  have re : tpow (tpow u n) k ∘ g = tpow u (k*n) := by
    funext x
    change (∏ i : Fin k, ∏ j : Fin n, u (x (finProdFinEquiv (i,j)))) = _
    have h := Fintype.prod_equiv (finProdFinEquiv (m:=k) (n:=n))
      (fun q => u (x (finProdFinEquiv q))) (fun t => u (x t)) (fun _ => rfl)
    rw [Fintype.prod_prod_type] at h
    exact h
  have pass := p.pull g
  rw [re] at pass
  refine ⟨_,pass,?_⟩
  intro t ht
  obtain ⟨z,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨w,hw,rfl⟩ := hz z hm
  exact (ImageAt.power w (fun i => im _ (hw i))).pull localg

end TensorBlocks
