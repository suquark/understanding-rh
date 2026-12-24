import RH.Digits.Fans.BinaryComputeSeed
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite

/-! The second total depends on the first fan. Only positive ranks are
freely assigned in each fan. A residue total is chosen for each
lane in addition to the positive ranks of the mask family. -/

namespace UniformDigits.BinaryCompute

private lemma two_fans (n d : ℕ) :
    ((2^d)^n)^2 = (2:ℕ)^(2*n*d) := by
  rw [←pow_mul,←pow_mul]
  exact congrArg (fun k : ℕ => (2:ℕ)^k) (by ring)

private lemma with_totals (Q n d : ℕ) :
    Q^n * (Q^n)^(d+1) = Q^(n*(d+2)) := by
  rw [←pow_mul,←pow_add]
  exact congrArg (fun k : ℕ => Q^k) (by ring)

theorem ordered_seed_count (v : Params) (n : ℕ) :
    Nat.card (Seed v n) =
      2^n * n.factorial * 2^(2*n*(bins v.B+1)) * (2^v.e)^(n*(bins v.B+2)) := by
  have two : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card,Fintype.card_bool]
  have perm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp [Nat.card_eq_fintype_card,Fintype.card_perm]
  have front : Nat.card (Fronts v n) = 2^(2*n*(bins v.B+1)) := by
    simp only [Fronts,Front,Face,Nat.card_fun,Nat.card_fin,Nat.card_zmod,two]
    exact two_fans n (bins v.B+1)
  have total : Nat.card (Masks v n) = (2^v.e)^n := by
    simp only [Masks,Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have pads : Nat.card (Pads v n) = (2^v.e)^(n*(bins v.B+2)) := by
    simp only [Pads,Face,Nat.card_prod,total,Nat.card_fun,Nat.card_fin]
    exact with_totals (2^v.e) n (bins v.B)
  rw [Nat.card_prod,pads,Nat.card_prod,front,Nat.card_prod,perm,Nat.card_fun,
    Nat.card_fin,Nat.card_zmod]

#print axioms ordered_seed_count
end UniformDigits.BinaryCompute
