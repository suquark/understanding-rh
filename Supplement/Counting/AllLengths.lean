module
public import Supplement.Counting.Padding
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {n b c e : ℕ}

lemma Block.tail (live : Live V) (hb : 0 < b) (p : Block V L u (2*c) (2*e) b)
    (n : ℕ) (hn : (2*e*Nat.clog 2 (Fintype.card X)+1)*b ≤ n) :
    At V L u c e n := by
  let a := Nat.clog 2 (Fintype.card X)
  let m := n%b
  let k := n/b
  have hm : m < b := Nat.mod_lt _ hb
  have hsum : k*b+m = n := Nat.div_add_mod' n b
  have hk : 2*e*a+1 ≤ k := (Nat.le_div_iff_mul_le hb).mpr hn
  have hkp : 0 < k := by omega
  have hbn : b ≤ k*b := le_mul_of_one_le_left (Nat.zero_le b) hkp
  have cost : Fintype.card (Fin m → X) ^ (2*e) ≤ 2^(k*b) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ ((2^a)^m)^(2*e) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _) _
      _ = 2^(2*e*a*m) := by rw [← pow_mul,← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) hm.le)
  rw [← hsum]
  exact (p.mult k hkp).pad live (hm.le.trans hbn) cost

variable [Nonempty X]

lemma Compares.tail (h : Compares V L u) (fin : V.Finite) (live : Live V)
    (c e : ℕ) (he : 0 < e) :
    ∃ N > 0, ∀ n ≥ N, At V L u c e n := by
  obtain ⟨d,hd,imp⟩ := block_rate fin live (2*c) (2*e) (by omega) L u
  obtain ⟨b,hb,p⟩ := h d (4*(2*e)) hd (by omega)
  exact ⟨_,by positivity,(imp b hb p).tail live hb⟩

/-- Every sufficiently large length supports a single finite alphabet of
binary images working simultaneously for all positive numbers of blocks. -/
theorem all_lengths (fin : V.Finite) (live : Live V) (h : Compares V L u)
    (c e : ℕ) (he : 0 < e) :
    ∃ N > 0, ∀ n ≥ N, Block V L u c e n ∧ At V L u c e n := by
  obtain ⟨d,_,imp⟩ := block_rate fin live c e he L u
  obtain ⟨N,hN,p⟩ := h.tail fin live d (4*e) (by omega)
  refine ⟨N,hN,fun n hn => ?_⟩
  have g := imp n (hN.trans_le hn) (p n hn)
  exact ⟨g,by simpa using g.mult 1 (by decide)⟩

end TensorBlocks
