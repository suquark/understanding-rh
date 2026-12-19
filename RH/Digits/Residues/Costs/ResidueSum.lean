module
public import RH.Digits.Residues.Survey.ResidueList
public import RH.Certificates.Logarithms.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An offset is a sum of scalar readings. Each occurrence of an index
charges the corresponding scalar once. Repetitions in the enumeration
are removed before the degree prescribes its multiplicity. -/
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

variable {X Y : Type}

def occurrences (a : Labels X) (d : X →₀ ℕ) (f : X → Y) : List Y :=
  letI := a.eq
  a.all.dedup.flatMap fun x => List.replicate (d x) (f x)

theorem counted (a : Labels X) (d : X →₀ ℕ) (f : X → Y) (u : Y → ℝ) :
    ((occurrences a d f).map u).sum = d.sum (fun x n => (n:ℝ) * u (f x)) := by
  let := a.eq
  let := a.census
  have h (l : List X) :
      ((l.flatMap fun x => List.replicate (d x) (f x)).map u).sum =
      (l.map fun x => (d x:ℝ) * u (f x)).sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
        List.sum_replicate,List.map_cons,List.sum_cons,ih,nsmul_eq_mul]
  have ha : (Finset.univ : Finset X) = a.all.dedup.toFinset := by
    ext i
    simp [a.cover i]
  rw [occurrences,h,Finsupp.sum_fintype _ _ (by intros; simp),ha,
    List.sum_toFinset _ (List.nodup_dedup _)]

def add (w : Y → Amount) (l : List Y) :=
  l.foldr (fun i v => (w i).add v) Amount.zero

theorem estimate (l : List Y) {w : Y → Amount} {u : Y → ℝ} {e : ℝ}
    (h : ∀ i, |(w i).val - u i| ≤ e) :
    |(add w l).val - (l.map u).sum| ≤ (l.length:ℝ)*e := by
  induction l with
  | nil => simp [add]
  | cons i l ih =>
    change |((w i).add (add w l)).val - (u i + (l.map u).sum)| ≤ _
    rw [Amount.val_add,add_sub_add_comm,List.length_cons,Nat.cast_succ]
    exact (abs_add_le ..).trans ((add_le_add (h i) ih).trans_eq (by ring))

def precision (k m : ℕ) := (k+1)*(m+1)-1

theorem precision_ok (k m : ℕ) :
    ((m:ℝ)+1)*(Grid.rounding (precision k m)).val = (Grid.rounding k).val := by
  have eq : ((precision k m:ℝ)+1) = (k+1:ℝ)*(m+1:ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ (k+1)*(m+1) by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)) : precision k m + 1 = (k+1)*(m+1))
  simp only [Grid.rounding,Amount.val_scale,Amount.val_nat]
  push_cast
  rw [eq]
  field_simp

end SectorSchema.Shift
end
