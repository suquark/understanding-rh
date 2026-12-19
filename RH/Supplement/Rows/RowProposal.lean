import RH.IntegerTest.Assembly.ResolveSearch

/-! From the two ordinary integers and a legal interval table, propose a
row bound and a page. The offset selects the temperature. The floor
constrains both search indices. Minimality is in the natural pairing order. -/
namespace ResidueGrowth.Ordinary.Request
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice Temperatures Peak

variable {j A : ℕ} (hj : 100000 ≤ j) (ha : 0 < A) (idx : Grid.Cases j A)
    (i floor : ℕ)

def heat := (run hj ha idx).k + i

theorem enough :
    let r := run hj ha idx
    Separated r.plan ∧ Fixed r.plan r.jobs (heat hj ha idx i) :=
  stable_for hj ha idx _ (Nat.le_add_right ..)

def passes (u : ℕ) : Bool :=
  let r := run hj ha idx
  exercise r.plan r.jobs (heat hj ha idx i) floor u

def index : ℕ :=
  let r := run hj ha idx
  selectPair r.plan r.jobs (heat hj ha idx i) floor (enough hj ha idx i).2

def pair : ℕ × ℕ := (index hj ha idx i floor).unpair

theorem minimal :
    let u := index hj ha idx i floor
    let a := pair hj ha idx i floor
    floor ≤ a.1 ∧ floor ≤ a.2 ∧ passes hj ha idx i floor u = true ∧
      ∀ t < u, passes hj ha idx i floor t = false := by
  let r := run hj ha idx
  have cert := selected_pair r.plan r.jobs (heat hj ha idx i) floor (enough hj ha idx i).2
  exact ⟨cert.1.1,cert.1.2,Nat.find_spec (exists_pair _ _ _ _ (enough hj ha idx i).2),cert.2.2⟩

theorem original :
    let r := run hj ha idx
    propose r.plan r.jobs r.k (fun k h => (stable_for hj ha idx k h).2)
        (heat hj ha idx i) = pair hj ha idx i 0 := by
  have h : (run hj ha idx).k ≤ heat hj ha idx i := Nat.le_add_right ..
  simp only [propose,dite_eq_left h]
  rfl

def result (N : ℕ) :=
  let r := run hj ha idx
  Peak.inspect r.plan r.jobs (heat hj ha idx i) (pair hj ha idx i floor).1 N

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance prime : PrimeBase rationals := PrimeBase.of_equiv identify

theorem later (N : ℕ) (h : (pair hj ha idx i floor).2 ≤ N) :
    ∃ l f, result hj ha idx i floor N = some (l,.high f,true) :=
  let r := run hj ha idx
  fixed_persistent r.plan r.jobs identify (ShortFit.allowedKit rationals) stock.1 stock.2
    (heat hj ha idx i) floor (enough hj ha idx i).1 (enough hj ha idx i).2 N h

end ResidueGrowth.Ordinary.Request
