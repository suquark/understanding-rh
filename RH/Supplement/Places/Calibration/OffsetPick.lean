module
public import RH.Certificates.Elimination.LogNames
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Fintype.Prod
public import RH.Tensor.Cost.Price
public import RH.Bounds.Reading.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose a common translation of the square mesh by arithmetic on the
observed rationals. Each coordinate rules out at most one translation. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis 
open Certified Certified.Watch OneTarget Filter
open ExactPrice
namespace ExactPrice.Offset

def count (m : ℕ) := m*2+1
lemma count_pos (m : ℕ) : 0 < count m := Nat.succ_pos _

variable {m : ℕ}
def low (z : ℚ) (j : Fin (count m)) := z + (count m + j.val - 1/2 : ℚ) / (3 * count m)
def high (z : ℚ) (j : Fin (count m)) := z + (count m + j.val + 1/2 : ℚ) / (3 * count m)
def stable (z : ℚ) (j : Fin (count m)) : Bool := decide (⌊low z j⌋ = ⌊high z j⌋)

lemma low_high (z : ℚ) (j : Fin (count m)) : low z j ≤ high z j := by
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma one_bad (z : ℚ) {i j : Fin (count m)} (h : i < j) :
    stable z i = true ∨ stable z j = true := by
  have hi : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast h
  have hj : (j.val:ℚ)+1 ≤ count m := by exact_mod_cast j.isLt
  have hc : (0:ℚ) < count m := by exact_mod_cast count_pos m
  have pos : (0:ℚ) < 3 * count m := by positivity
  have p : high z i ≤ low z j :=
    add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hi]) pos.le)
  have q : high z j ≤ low z i + 1 := by
    unfold high low
    rw [add_assoc z]
    apply add_le_add le_rfl
    field_simp
    linarith only [hj,hc,Nat.cast_nonneg (α:=ℚ) i.val]
  have a := Int.floor_mono (low_high z i)
  have b := Int.floor_mono p
  have c := Int.floor_mono (low_high z j)
  have d := Int.floor_mono q
  rw [Int.floor_add_one] at d
  simp only [stable,decide_eq_true_eq]
  omega

def safe (x : Fin m → Grid) (j : Fin (count m)) : Bool :=
  decide (∀ i : Fin m, ∀ d : Fin 2, stable (x i d) j = true)

lemma available (x : Fin m → Grid) : (Finset.univ.filter (fun j => safe x j = true)).Nonempty := by
  by_contra no
  have h (j : Fin (count m)) : ∃ t : Fin m × Fin 2, stable (x t.1 t.2) j ≠ true := by
    by_contra! bad
    exact no ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,decide_eq_true fun i d => bad (i,d)⟩⟩
  choose t he using h
  have inj : Function.Injective t := by
    intro i j e
    have a := he i
    rw [e] at a
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((one_bad _ h).elim a (he j))
    · exact h
    · exact False.elim ((one_bad _ h).elim (he j) a)
  have hc := Fintype.card_le_of_injective t inj
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  unfold count at hc
  omega

def pick (x : Fin m → Grid) : Fin (count m) :=
  (Finset.univ.filter (fun j => safe x j = true)).min' (available x)

lemma picked (x : Fin m → Grid) (i : Fin m) (d : Fin 2) :
    ⌊low (x i d) (pick x)⌋ = ⌊high (x i d) (pick x)⌋ := by
  have h : safe x (pick x) = true :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (available x))).2
  exact of_decide_eq_true ((of_decide_eq_true h) i d)

end ExactPrice.Offset
end
