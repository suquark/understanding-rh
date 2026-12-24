import Supplement.Sector.TicketSearch
import Supplement.Sector.TicketWinnerScan

/- Preserve the totals identifying every sector. The first violating member
   uses the solution already printed by the finite search. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch Filter
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open UniformDigits Disk.Binary TicketLower

namespace TicketInput.Program
variable {J t : ℕ} (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t)
    (e : Fin (C J t) → ℤ) (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)

abbrev Legs := Axis (input hJ ht) (count hJ ht) (Intervals.gridTable J t e 1)
def make (request : ℕ) := sector (input hJ ht) (count hJ ht)
  (Intervals.gridTable J t e 1) (scaleFor J t request)

/-- The full input label, array and total score are retained together. -/
def numbered (request M : ℕ) : List (WithTotals (Legs hJ ht e)) :=
  namedScan (indices _) (indices _) (make hJ ht e request) M

def selectedAt (request : ℕ) : Option (WithTotals (Legs hJ ht e)) :=
  let out := searchAt hJ ht e he request
  pick (count hJ ht) (target hJ ht) (allowance hJ ht e request)
    (prefixAt out.1) out.2.2.1 (numbered hJ ht e request out.1)

def selected : Option (WithTotals (Legs hJ ht e)) :=
  let out := search hJ ht e he
  pick (count hJ ht) (target hJ ht) (allowance hJ ht e 0)
    (prefixAt out.1) out.2.2.1 (numbered hJ ht e 0 out.1)

theorem original_order (request M : ℕ) :
    (numbered hJ ht e request M).map WithTotals.entry = candidatesAt hJ ht e request M :=
  namedScan_eq ..

theorem numbered_ok (request : ℕ) {M : ℕ} {r : WithTotals (Legs hJ ht e)}
    (hr : r ∈ numbered hJ ht e request M) :
    0 < r.N ∧ r.N ≤ M ∧ (∀ i, r.powers i ≤ M) ∧ (∀ i, r.degrees i ≤ M) ∧
    make hJ ht e request r.N r.powers r.degrees = (r.array,r.score) ∧ hasOdd r.array = true :=
  namedScan_valid _ _ _ hr

theorem every_rate (request : ℕ := 0) :
    let out := searchAt hJ ht e he request
    let p := prefixAt out.1
    ∀ x : Certificate.Column → ℝ,
      (sheet (requests p) p.arithmetic).holds 0 (x ∘ Certificate.name) →
      (∀ a, 0 ≤ x (Certificate.name (global a))) →
      ∃ r ∈ numbered hJ ht e request out.1, 0 < r.N ∧ hasOdd r.array = true ∧
        x (Certificate.name (global (target hJ ht))) + (allowance hJ ht e request).val +
          10*count hJ ht <
        (x (Certificate.name (global r.array)) + r.score.val) / (r.N : ℝ) := by
  intro out p x h pos
  obtain ⟨u,hu,rate⟩ := all_solutions hJ ht e he request x h pos
  have valid : u ∈ (numbered hJ ht e request out.1).map WithTotals.entry := by
    rw [original_order,← (search_ok hJ ht e he request).2.2.1]
    exact hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp valid
  obtain ⟨hn,_,_,_,_,odd⟩ := numbered_ok hJ ht e request hr
  refine ⟨r,hr,hn,odd,?_⟩
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact rate

theorem selected_ok (request : ℕ := 0) :
    let out := searchAt hJ ht e he request
    let q := prefixAt out.1
    let sol := out.2.2.1
    let x := Certificate.answer q sol
    ∃ r ∈ numbered hJ ht e request out.1,
      selectedAt hJ ht e he request = some r ∧
      winner (count hJ ht) (target hJ ht) (allowance hJ ht e request) q sol out.2.1 = some r.entry ∧
      0 < r.N ∧ r.N ≤ out.1 ∧ (∀ i, r.powers i ≤ out.1) ∧ (∀ i, r.degrees i ≤ out.1) ∧
      make hJ ht e request r.N r.powers r.degrees = (r.array,r.score) ∧ hasOdd r.array = true ∧
      (x (global (target hJ ht))).val + (allowance hJ ht e request).val + 16*count hJ ht*Real.log 2 <
        ((x (global r.array)).val + r.score.val) / (r.N:ℝ) ∧
      (x (global (target hJ ht))).val + (allowance hJ ht e request).val + 10*count hJ ht <
        ((x (global r.array)).val + r.score.val) / (r.N:ℝ) :=
  scan_winner (n:=count hJ ht) (T:=target hJ ht) (B:=allowance hJ ht e request)
    (indices _) (indices _) (make hJ ht e request) (finishes hJ ht e he request)

/-- Specializing the two certificates to zero recovers the original entry points. -/
theorem original_ok :
    let out := search hJ ht e he
    0 < out.1 ∧ Certificate.check (prefixAt out.1) out.2.2.1 = true ∧
      ∃ r ∈ numbered hJ ht e 0 out.1, selected hJ ht e he = some r ∧ hasOdd r.array = true := by
  have h := search_ok hJ ht e he 0
  obtain ⟨r,hr,win,_,_,_,_,_,_,odd,_⟩ := selected_ok hJ ht e he 0
  exact ⟨h.1,h.2.2.2.1,r,hr,win,odd⟩

end TicketInput.Program
