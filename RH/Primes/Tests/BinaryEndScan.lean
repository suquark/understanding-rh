import RH.Primes.Tests.BinaryEndGrid

/-! All prime membership tests compare the argument with rational
endpoints. Include both boundaries of every translated cell. -/
open Finset Real
namespace Disk.Binary

def endpoint (J t : ℕ) (j : ℤ) (k : ℕ) (p : Nat.Primes) : ℚ :=
  (2:ℚ)^j * (1 + (k:ℚ)/C J t) * X J t / p.val

/-- A hit has a strict left and a weak right inequality. -/
def rationalPrimes (J t : ℕ) (e : Fin (C J t) → ℤ) (s : ℚ) : Finset Nat.Primes :=
  (primes J t).filter (fun p => ∃ i, endpoint J t (e i) i.val p < s ∧
    s ≤ endpoint J t (e i) (i.val+1) p)

def passAt (J t : ℕ) (e : Fin (C J t) → ℤ) (s : ℚ) : Bool :=
  let P := rationalPrimes J t e s
  let n := m J t
  decide (growth P ^ n ≤ (2^n * n^32) ^ period P)

def marks (J t : ℕ) (e : Fin (C J t) → ℤ) : Finset ℚ :=
  (((univ : Finset (Fin (C J t))) ×ˢ primes J t) ×ˢ ({0,1} : Finset ℕ)).image
    fun ((i,p),a) => endpoint J t (e i) (i.val+a) p

variable {J t : ℕ} {e : Fin (C J t) → ℤ}

theorem endpoint_mark (e : Fin (C J t) → ℤ) {p : Nat.Primes} (hp : p ∈ primes J t)
    (i : Fin (C J t)) (k : ℕ) (hk : k = i.val ∨ k = i.val+1) :
    endpoint J t (e i) k p ∈ marks J t e := by
  rcases hk with rfl|rfl
  · exact mem_image.mpr ⟨((i,p),0),by simp [hp],rfl⟩
  · exact mem_image.mpr ⟨((i,p),1),by simp [hp],rfl⟩

theorem endpoint_cast (J t : ℕ) (j : ℤ) (k : ℕ) (p : Nat.Primes) :
    (endpoint J t j k p : ℝ) = (2:ℝ)^j*z J t k*X J t/p.val := by
  unfold endpoint z
  push_cast
  rfl

theorem mem_selected (p : Nat.Primes) (x : ℝ) :
    p ∈ selected J t e x ↔ p ∈ primes J t ∧
      ∃ i, (endpoint J t (e i) i.val p:ℝ) < x ∧ x ≤ (endpoint J t (e i) (i.val+1) p:ℝ) := by
  classical
  rw [selected,mem_filter]
  refine and_congr_right fun _ => exists_congr fun i => ?_
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hX : 0 < (X J t:ℝ) := by exact_mod_cast X_pos J t
  rw [endpoint_cast,endpoint_cast,lt_div_iff₀ hX,div_le_iff₀ hX,
    div_lt_iff₀ hp,le_div_iff₀ hp]

theorem rationalPrimes_ok (J t : ℕ) (e : Fin (C J t) → ℤ) (s : ℚ) :
    rationalPrimes J t e s = selected J t e s := by
  ext p
  rw [rationalPrimes,mem_filter,mem_selected]
  simp only [Rat.cast_lt,Rat.cast_le]

theorem passAt_iff (J t : ℕ) (e : Fin (C J t) → ℤ) (s : ℚ) :
    passAt J t e s = true ↔ Pass (m J t) (selected J t e s) := by
  rw [passAt,decide_eq_true_eq,rationalPrimes_ok]
  rfl

end Disk.Binary
