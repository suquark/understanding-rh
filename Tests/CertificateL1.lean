import Tests.Support.Payments
import RH.Prices.Places.Joint.PayerRows

/-! Tiny tests of the actual rational certificate, with one prime.
The two signed entries 3 and -4 give mass 7. For a local log price
of zero and rate one the global price log k must satisfy k ≤ 7.
Testing above and below this threshold distinguishes a squared mass,
a residual half, and the old Euclidean norm. -/
namespace ExactPrice.CertificateL1
open Certified Certified.Watch Certified.RationalRead ExactPrice.Issue ExactPrice.RationalOnly

private def cell (a b : ℚ) : RawCode where
  n := 2
  m := 1
  site := fun _ => 0
  color := fun _ i => i.val
  coeff := fun i => if i = 0 then a else b
  ok := by
    refine ⟨fun x y h => Fin.ext (h 0),fun _ f => ⟨f 0,?_⟩⟩
    intro i
    rw [Subsingleton.elim i 0]

private def primeTwo : Nat.Primes := ⟨2,by decide⟩
private def job (n : ℕ) : Job :=
  ⟨{primeTwo},cell 3 (-4),by decide,(n+1:ℕ),by exact_mod_cast Nat.succ_pos n⟩
private def simple (n : ℕ) : GroundInput := ⟨[],[⟨job n,[],[]⟩]⟩
private def wired : GroundInput := ⟨[],[⟨job 0,[],[(0,0)]⟩]⟩
private def repeated (n : ℕ) : GroundInput := ⟨[],[⟨job 0,[],[]⟩,⟨job n,[],[]⟩]⟩

private def readMass (j : Job) (p : ↥j.primes) : Option ℕ :=
  (Issue.tag (Issue.atPrime j p j.cell)).map fun z => z.2.2.1

private def accepts (n k : ℕ) : Bool :=
  Certificate.check (simple n) [.zero,.ofNat k]

private def solved (g : GroundInput) : Bool :=
  (Payments.solve g).any (Certificate.check (Payments.augment g))

#guard l1Mass (cell 3 (-4)) == 7
#guard l1Mass (cell (-5) 2) == 7
#guard l1Mass (cell 0 (-6)) == 6
#guard l1Mass (cell 0 0) == 0
#guard integerTarget (cell 3 (-4))
#guard !integerTarget (cell 0 0)
#guard !integerTarget (cell (1/2) 3)
#guard readMass (job 0) ⟨primeTwo,by simp [job]⟩ == some 7

-- The two columns appear in the order local, global.
#guard (Certificate.keys (simple 0)).length == 2
#guard accepts 0 6 && accepts 0 7 && !(accepts 0 8)
#guard !Certificate.check (simple 0) [.zero]
#guard !Certificate.check (simple 0) [.zero,.ofNat 7,.zero]
-- Rate two divides only the global log price.
#guard accepts 1 49 && !(accepts 1 50)
-- Tasks at different rates share the global column but have distinct
-- local columns. Restating the same task cannot add another column.
#guard (Certificate.keys (repeated 0)).length == 2
#guard (Certificate.keys (repeated 1)).length == 3
#guard Certificate.check (repeated 1) [.zero,.ofNat 7,.zero]
#guard !Certificate.check (repeated 1) [.zero,.ofNat 8,.zero]
-- A wire has three unit entries. Its allowance is log 1 even here.
#guard (gridWire 0 0).n == 4
#guard l1Mass (gridWire 0 0) == 2
#guard List.ofFn (gridWire 0 0).coeff == [1,0,0,1]
#guard (Certificate.keys wired).length == 4
#guard Certificate.check wired [.zero,.ofNat 7,.zero,.zero]
#guard !Certificate.check wired [.zero,.ofNat 7,.zero,.ofNat 2]
#guard (Certificate.issue (simple 0)).any (Certificate.check (simple 0))
#guard solved (simple 0)
#guard solved wired

end ExactPrice.CertificateL1
