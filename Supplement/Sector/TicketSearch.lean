import Supplement.Sector.TicketProgram
import Supplement.Sector.TicketWinner
import RH.Primes.Search.WideStop

/- The exponent H is computed before the shifts. For any allowed shift vector
   only its rational outer table enters the sector search. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch Filter
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open UniformDigits Disk.Binary TicketLower

namespace TicketInput.Program
variable {J t : ℕ} (hJ : 100000 ≤ J) (ht : OneParameters.threshold J ≤ t)
    (e : Fin (C J t) → ℤ) (he : ∀ i, -(t:ℤ) ≤ e i ∧ e i < t)

/-- One integer block size and one exponent for all the shifts. -/
def count := OnePeriod.block (input hJ ht)
def target := original (input hJ ht) (count hJ ht)
def scaleFor (J t request : ℕ) : TicketAmounts.LayerScale :=
  ⟨RampWindow.Wide.spacing J t, request⟩
def minimumA := TicketAmounts.minimumA (input hJ ht) (count hJ ht)
  (Intervals.gridTable J t e 1) (RampWindow.Wide.spacing J t) (m J t + extra)
def allowance (request : ℕ := 0) := TicketAmounts.basePrice (input hJ ht) (count hJ ht)
  (Intervals.gridTable J t e 1) (scaleFor J t request) (m J t + extra)
def candidatesAt (request : ℕ) := pages (input hJ ht) (count hJ ht)
  (Intervals.gridTable J t e 1) (scaleFor J t request)
def candidates := candidatesAt hJ ht e 0

def passesAt (request M : ℕ) := checkAt (count hJ ht) (target hJ ht)
  (allowance hJ ht e request) (candidatesAt hJ ht e request) M
def passes := passesAt hJ ht e 0

include he in
theorem finishes (request : ℕ := 0) : ∀ᶠ M in atTop, passesAt hJ ht e request M = true := by
  obtain ⟨outer,core,reg,printed⟩ := TicketAmounts.regular J t hJ ht e he
  exact succeeds (input hJ ht) (Intervals.gridTable J t e 1) (scaleFor J t request)
    (TicketAmounts.direct_scale hJ ht e he (RampWindow.Wide.spacing_spec J t).1 _ _) le_rfl reg printed

/-- The first passing depth, retained sectors, one solution and the elimination
steps for both systems. A request below minimumA is raised to that minimum. -/
def searchAt (request : ℕ) :=
  report (count hJ ht) (target hJ ht) (allowance hJ ht e request)
    (candidatesAt hJ ht e request) (finishes hJ ht e he request)

/-- Original search, with no additional lower bound on A. -/
def search := searchAt hJ ht e he 0

theorem search_ok (request : ℕ := 0) :
    let out := searchAt hJ ht e he request
    let p := prefixAt out.1
    let sol := out.2.2.1
    0 < out.1 ∧ (∀ k < out.1, 0 < k → passesAt hJ ht e request k ≠ true) ∧
      out.2.1 = candidatesAt hJ ht e request out.1 ∧ Certificate.check p sol = true ∧
      (readSteps out.2.2.2.1).map (fun u => (Certificate.keys p).map u) = some sol ∧
      readSteps out.2.2.2.2 = none ∧
      Selected (count hJ ht) (target hJ ht) (allowance hJ ht e request) p sol out.2.1 := by
  have done : ∀ᶠ M in atTop, checkAt (count hJ ht) (target hJ ht)
      (allowance hJ ht e request) (candidatesAt hJ ht e request) M = true := finishes hJ ht e he request
  obtain ⟨pos,least,same,checked,recover,fail⟩ := report_ok done
  exact ⟨pos,least,same,checked,recover,fail,report_winner done⟩

theorem all_solutions (request : ℕ := 0) :
    let out := searchAt hJ ht e he request
    let p := prefixAt out.1
    ∀ x : Certificate.Column → ℝ,
      (sheet (requests p) p.arithmetic).holds 0 (x ∘ Certificate.name) →
      (∀ a, 0 ≤ x (Certificate.name (global a))) →
      ∃ r ∈ out.2.1,
        (r.1 : ℝ) * (x (Certificate.name (global (target hJ ht))) +
          (allowance hJ ht e request).val + 10*count hJ ht) <
        x (Certificate.name (global r.2.1)) + r.2.2.val := by
  have done : ∀ᶠ M in atTop, checkAt (count hJ ht) (target hJ ht)
      (allowance hJ ht e request) (candidatesAt hJ ht e request) M = true := finishes hJ ht e he request
  have pass := (Nat.find_spec ((eventually_gt_atTop 0).and done).exists).2
  exact every_solution pass

end TicketInput.Program
