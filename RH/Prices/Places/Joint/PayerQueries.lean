module
public import RH.Certificates.Sheet.CertifiedStage
public import RH.Certificates.Tables.EntryIndex

/-! Each integer target and each wire receive an explicit upper
and lower price test at every prime on the list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
namespace ExactPrice.Payments

variable (j : RationalRead.Job) (p : ↥j.primes)

lemma live_cell : live j.cell.coeff = true := (Bool.and_eq_true _ _).mp j.ok |>.1

def selected := Entry.chosen p.val.val j.cell.coeff (live_cell j)
def exponent := digits p.val.val (j.cell.coeff (selected j p))

theorem selected_ok : maximum p.val.val j.cell.coeff (selected j p) = true :=
  Entry.valid p.val.val j.cell.coeff (live_cell j)

def cap : RationalRead.Query j :=
  ⟨(p,.bounds j.cell (selected j p)),selected_ok j p⟩

abbrev Line := Grid × Grid
def wire (e : Line) := gridWire e.1 e.2
def start (e : Line) : Fin (wire e).n := wireIndex.symm (0,0)

lemma wire_one (e : Line) : (wire e).coeff (start e) = 1 := by
  simp [wire,gridWire,start]

lemma wire_digit (e : Line) (p : ℕ) : digits p ((wire e).coeff (start e)) = 0 := by
  rw [wire_one]
  simp [digits]

def wireCap (e : Line) : RationalRead.Query j :=
  ⟨(p,.bounds (wire e) (start e)),by
    simp only [PrimeRule.check,decide_eq_true_eq,maximum]
    refine ⟨by rw [wire_one]; exact one_ne_zero,?_⟩
    intro i hi
    rw [wire_one]
    have hit : (wire e).coeff i = 1 := by
      change (if (wireIndex i).1 = (wireIndex i).2 then (1:ℚ) else 0) = _
      split
      · rfl
      · exact (hi (ite_eq_right ‹_›)).elim
    rw [hit]⟩

def includeBounds (b : Issue.Panel) : Issue.Panel :=
  ⟨b.target,b.localRules ++ b.target.order.flatMap
    (fun v => cap b.target v :: b.wires.map (wireCap b.target v)),b.wires⟩

end ExactPrice.Payments
end
