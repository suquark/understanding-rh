module
public import RH.Digits.Residues.Costs.ResidueSum
import Mathlib.Tactic.FieldSimp

/-! The same signed receipts suffice for every degree. A tap contributes
its intercept divided by the scale, a row contributes its negative.
The final scalar is the negative of the total dummy charge. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
open ExactPrice ExactPrice.Residue
namespace SectorSchema.Shift
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window Graded

open Raw
variable {L X I : Type}
abbrev Source (X I : Type) := Option (X ⊕ I)

def terms (a : Raw L X I) (d : Deg X I) : List (Source X I) :=
  occurrences a.taps d.2 (some ∘ Sum.inr) ++
  occurrences a.rows d.1 (some ∘ Sum.inl)

def compute (a : Raw L X I) (read : ℕ → Source X I → Amount)
    (k : ℕ) (u : Slot X I) : Amount :=
  let l := terms a u.2
  let w := read (precision k l.length)
  (w none).add ((add w l).scale (1/(u.1:ℚ)))

variable (T : Bose (𝓞 ℚ) L X) (t c : ℝ)
noncomputable def values : Source X T.I → ℝ
  | none => -c
  | some (.inr i) => (T.loc i).b / t
  | some (.inl x) => -((T.row x).b / t)

theorem expansion (a : Raw L X T.I) (d : Deg X T.I) :
    ((terms a d).map (values T t c)).sum = T.score t d := by
  rw [terms,List.map_append,List.sum_append,counted,counted]
  change (d.2.sum (fun i n => (n:ℝ) * ((T.loc i).b/t)) +
    d.1.sum (fun x n => (n:ℝ) * (-((T.row x).b/t)))) =
    (d.2.sum (fun i n => (n:ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n:ℝ) * (T.row x).b))/t
  rw [sub_div]
  simp only [Finsupp.sum, Finset.sum_div, mul_neg, Finset.sum_neg_distrib,
    mul_div_assoc,sub_eq_add_neg]

theorem shrink (n : ℕ) (x y e : ℝ) (h : |x-y| ≤ e) :
    |1/(n:ℝ)*x-y/n| ≤ e := by
  rw [one_div,inv_mul_eq_div,← sub_div,abs_div, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with eq|p
  · simpa [eq] using (abs_nonneg (x-y)).trans h
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast p)).trans h

theorem correct (a : Raw L X T.I) (read : ℕ → Source X T.I → Amount)
    (by_name : ∀ k i, |(read k i).val - values T t c i| ≤ (Grid.rounding k).val)
    (k : ℕ) (u : Slot X T.I) :
    |(compute a read k u).val - (T.score t u.2 / u.1 - c)| ≤ (Grid.rounding k).val := by
  let l := terms a u.2
  let j := precision k l.length
  have h := estimate l (by_name j)
  rw [show (l.map (values T t c)).sum = _ from expansion T t c a u.2] at h
  have hc : |(read j none).val - (-c)| ≤ (Grid.rounding j).val := by_name j none
  rw [compute,Amount.val_add,Amount.val_scale]
  push_cast
  rw [sub_eq_neg_add (T.score t u.2 / u.1),add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add hc (shrink u.1 _ _ _ h)).trans_eq ?_)
  rw [← precision_ok k l.length,add_mul,one_mul,add_comm]

end SectorSchema.Shift
end
