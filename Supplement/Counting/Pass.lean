module
public import Supplement.Counting.Images
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X Y : Type} [Field K] {V : Set (Obj K S)}
variable {n m k c e : ℕ} {L : Layout S X} {M : Layout S Y}
variable {u : X → K} {v : Y → K}

def pl (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := Layout.pi fun _ => L

def Pass [Fintype X] (n c e : ℕ) (u : X → K) (W : Finset (X → K)) : Prop :=
  W.card ^ e ≤ 2^n ∧ ∀ f : X → K, (∀ i, ShortEntry ((c*n:ℕ):ℝ) (f i)) →
    (∀ w ∈ W, f ⬝ᵥ w = 0) → f ⬝ᵥ u = 0

def Repeatable [Fintype X] (n c e : ℕ) (u : X → K) (W : Finset (X → K)) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ Z : Finset ((Fin k → X) → K), Pass (k*n) c e (tpow u k) Z ∧
    ∀ z ∈ Z, ∃ w : Fin k → X → K, (∀ i, w i ∈ W) ∧ z = tpi w

def At [Fintype X] (V : Set (Obj K S)) (L : Layout S X) (u : X → K)
    (c e n : ℕ) : Prop :=
  ∃ W, Pass n c e (tpow u n) W ∧ ∀ w ∈ W, ImageAt V n (pl L n) w

def Compares [Fintype X] (V : Set (Obj K S)) (L : Layout S X) (u : X → K) : Prop :=
  ∀ c e : ℕ, 0 < c → 0 < e → ∃ n > 0, At V L u c e n

lemma cap_length (V : Set (Obj K S)) (hf : V.Finite) :
    ∃ A : ℕ, ∀ n : ℕ, ∀ y ∈ V^n, y.Light ((A*n:ℕ):ℝ) := by
  let A : Alpha K S := (fun v => (1,v)) '' V
  obtain ⟨a,b⟩ := words_light (show A.Finite from hf.image _)
  refine ⟨a,fun n y hy => ?_⟩
  rw [Nat.cast_mul]
  apply b
  induction n generalizing y with
  | zero =>
    rw [pow_zero, Set.mem_one] at hy
    exact hy.symm ▸ word_one
  | succ n ih =>
    rw [pow_succ] at hy
    obtain ⟨z,hz,t,ht,rfl⟩ := hy
    exact word_mul (ih z hz) (word_single ⟨t,ht,rfl⟩ (by decide : 0<1))

lemma ImageAt.paid (h : ImageAt V n L u) {a : ℕ}
    (bound : ∀ o ∈ V^n, o.Light (a:ℝ)) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry a (d*u i) := by
  obtain ⟨r,hr,f,_,hb,hu⟩ := h
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp (bound r.obj hr)
  let _ := Fintype.ofFinite r.X
  refine ⟨d,hd,fun i => ?_⟩
  rw [hu, finsum_eq_sum_of_fintype,mul_sum]
  apply ShortEntry.mono (a:=bits r.X + ((a:ℝ) - bits r.X)) _ (by linarith)
  apply ShortEntry.sum
  intro x
  rcases hb (x,i) with hx|hx
  · rw [hx,mul_zero,mul_zero]; exact ShortEntry.zero _
  · rw [hx,mul_one]; exact g x

lemma short_iff (E : ℚ ≃+* K) (h : ℕ) (x : K) :
    ShortEntry (h:ℝ) x ↔ ∃ z : ℤ, (z:K) = x ∧ |z| ≤ 2^h := by
  constructor
  · intro hx
    obtain ⟨z,hz,b⟩ := hx E
    rw [Real.rpow_natCast] at b
    exact ⟨z,hz,by exact_mod_cast b⟩
  · rintro ⟨z,rfl,b⟩
    exact ShortEntry.int z (by rw [Real.rpow_natCast]; exact_mod_cast b)

lemma zero_cast (E : ℚ ≃+* K) (z : ℤ) : (z:K) = 0 ↔ z = 0 := by
  rw [← map_intCast E, map_eq_zero_iff E E.injective, Int.cast_eq_zero]

lemma dot_cast [Fintype X] (E : ℚ ≃+* K) {z : X → ℤ} {d : K} (hd : d ≠ 0)
    (hz : ∀ i, (z i:K) = d*u i) (g : X → ℤ) :
    g ⬝ᵥ z = 0 ↔ (fun i => (g i:K)) ⬝ᵥ u = 0 := by
  rw [← zero_cast E (g ⬝ᵥ z)]
  have he : (↑(g ⬝ᵥ z):K) = d * ((fun i => (g i:K)) ⬝ᵥ u) := by
    unfold dotProduct
    rw [Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul,hz,mul_left_comm]
  rw [he,mul_eq_zero,or_iff_right hd]

end TensorBlocks
