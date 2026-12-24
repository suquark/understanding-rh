module
public import Supplement.Copy.Subset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Reassign the complete list of position permutations while preserving every transition count on single words. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Permuted

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] {K n : ℕ}

def incidence (action : X → Equiv.Perm Y) (x : X) (ij : Y × Y) :=
  if action x ij.1 = ij.2 then 1 else 0

omit [Nonempty Y] in
lemma rowSum (action : X → Equiv.Perm Y) (c : X → ℕ) (y : Y) :
    ∑ z : Y, tally (incidence action) c (y,z) = ∑ x, c x := by
  unfold tally
  rw [sum_comm]
  simp [incidence]

theorem dictionary [DecidableEq X] (action : X → Equiv.Perm Y)
    (less : (K+1)^Fintype.card (Y × Y) < 2^K) :
    ∃ σ : X → X, (univ.image σ).card < K ∧
      ∀ y z : Y, Fintype.card {x // action x y = z} =
        Fintype.card {x // action (σ x) y = z} := by
  have bin : ∀ x i, incidence action x i ≤ 1 := by
    intro x i
    unfold incidence
    split <;> decide
  obtain ⟨c,small,eq⟩ := compress _ bin less (fun _ => 1)
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have size : Fintype.card (Σ x, Fin (c x)) = Fintype.card X := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    rw [← rowSum action c y₀,eq,rowSum]
    simp
  let e : X ≃ (Σ x, Fin (c x)) := Fintype.equivOfCardEq size.symm
  let σ : X → X := fun x => (e x).1
  have sub : univ.image σ ⊆ supp c := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_supp.mpr (Nat.zero_lt_of_lt (e x).2.isLt)
  refine ⟨σ,lt_of_le_of_lt (card_le_card sub) small,?_⟩
  intro y z
  let g : (Σ x, Fin (c x)) → ℕ := fun u => incidence action u.1 (y,z)
  have count : ∑ x, incidence action (σ x) (y,z) = tally (incidence action) c (y,z) := by
    change ∑ x, g (e x) = _
    rw [e.sum_comp g,Fintype.sum_sigma]
    simp [g,tally]
  rw [eq] at count
  simpa [Fintype.card_subtype,incidence,tally] using count.symm

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Sorting (n : ℕ) := Equiv.Perm (Fin n)

/-- Bit i moves to position π i. -/
def act (π : Sorting n) : Equiv.Perm (Word n) where
  toFun y j := y (π.symm j)
  invFun y j := y (π j)
  left_inv y := by ext j; simp
  right_inv y := by ext j; simp

lemma binary_limit (h : 4 ≤ n) :
    (8^n+1)^Fintype.card (Word n × Word n) < 2^(8^n) := by
  have gap : 3*n+1 < 2^n := by
    induction n, h using Nat.le_induction with
    | base => decide
    | succ n h ih => rw [pow_succ]; omega
  have up : 8^n+1 ≤ 2^(3*n+1) := by
    rw [pow_succ,pow_mul]
    change 8^n+1 ≤ 8^n*2
    have : 0 < (8:ℕ)^n := by positivity
    omega
  have size : Fintype.card (Word n × Word n) = 4^n := by
    simp [Word,ZMod.card,←mul_pow]
  rw [size]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left up _)
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have strong := Nat.mul_lt_mul_of_pos_right gap (by positivity : 0 < 4^n)
  rw [← mul_pow] at strong
  exact strong

theorem sparse_permutations (n : ℕ) :
    ∃ σ : Sorting n → Sorting n, (univ.image σ).card ≤ 8^n ∧
      ∀ y z : Word n, Fintype.card {π : Sorting n // act π y = z} =
        Fintype.card {π : Sorting n // act (σ π) y = z} := by
  by_cases h : 4 ≤ n
  · obtain ⟨σ,r,eq⟩ := dictionary act (binary_limit h)
    exact ⟨σ,r.le,eq⟩
  refine ⟨id,?_,fun _ _ => rfl⟩
  apply (card_le_univ _).trans
  rw [Fintype.card_perm,Fintype.card_fin]
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

end Permuted
end
