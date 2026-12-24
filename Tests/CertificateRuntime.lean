import RH.Primes.Tests.BinaryEndInteger
import RH.Primes.Witnesses.BinaryMomentWitness

namespace Disk.Binary.CertificateRuntime

-- Use the production product of endpoint ratios. A strict comparison
-- at 2^c fails at equality, including when c = 0 and the list is empty.
private def charge (c : ℕ) (D : Finset (ℚ × ℚ)) : Bool :=
  belowPow c (∏ d ∈ D, d.2 / d.1)

private def allShifts (t n : ℕ) (p : (Fin n → Fin (2*t)) → Bool) : Bool :=
  decide (∀ a, p a = true)

example (J t : ℕ) (e : Fin (C J t) → ℤ) :
    checkShift J t e = charge C₀ (failed J t e) := rfl
example (J t : ℕ) : checkLong J t =
    allShifts t (C J t) (fun a => checkShift J t (shifts J t a)) := rfl
example (J t : ℕ) : checkScale J t =
    (if 2*t < C₀ then true else checkLong J t) := rfl

#guard charge 1 ∅ && !(charge 0 ∅)
#guard !(charge 1 {(1,2)}) && charge 2 {(1,2)}
#guard !(charge 2 {(1,2),(2,4)}) && charge 3 {(1,2),(2,4)}
#guard charge 2 {(1,2),(3,11/2)} && !(charge 2 {(1,2),(3,13/2)})
#guard !(charge 5000 {(1,2^5000)}) && charge 5001 {(1,2^5000)}
-- The integer part of (3/2)^5000 has 2925 binary digits.
#guard !(charge 2924 {(1,(3/2)^5000)}) && charge 2925 {(1,(3/2)^5000)}
-- Check the full finite loop separately. At t=0 there is no assignment to
-- a nonempty domain. For t=1 all assignments are included in this loop.
#guard allShifts 0 1 (fun _ => false)
#guard !(allShifts 0 0 (fun _ => false))
#guard !(allShifts 1 2 (fun _ => false))
#guard !(allShifts 1 2 (fun a => decide (a 0 = a 1)))
#guard !(allShifts 1 2 (fun a => decide ((a 0).val ≠ 1 ∨ (a 1).val ≠ 1)))
#guard allShifts 1 2 (fun a => decide ((a 0).val < 2))

-- A right endpoint represents the open interval to its left. Include
-- every interior endpoint, coalescing repeats and clipping both ends.
#guard probePoints {7/3,1,2,2,5/2} 1 (5/2) == {1,2,7/3,5/2}
#guard probePoints {7/3,1,2,2,5/2} 2 (12/5) == {2,7/3,12/5}
#guard probePoints {1,3} 2 2 == {2}
#guard probePoints {1,3} 2 1 == ∅
#guard firstTrue (probePoints {7/3,1,2,2,5/2} 1 (5/2)) (fun s => decide (s > 2)) == some (7/3)
#guard firstTrue (probePoints {7/3,1,2} 1 (5/2)) (fun s => decide (s > 5/2)) == none
end Disk.Binary.CertificateRuntime
