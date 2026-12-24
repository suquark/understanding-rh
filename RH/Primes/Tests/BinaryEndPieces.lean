import RH.Primes.Tests.BinaryEndScan

/-! Use both ends of each translated cell, together with the two ends of the
search interval. On the gap (l,d] between consecutive marks, use the list
at d for the whole gap. -/
open Finset
namespace Disk.Binary

def cutMarks (J t : ℕ) (e : Fin (C J t) → ℤ) : Finset ℚ :=
  insert (1 / (b t : ℚ)) (insert (b t : ℚ) (marks J t e))

/-- Take the least strictly larger mark for each possible left endpoint. -/
def gaps (E : Finset ℚ) : Finset (ℚ × ℚ) :=
  E.biUnion fun x => if h : (E.filter (x < ·)).Nonempty then
    {(x,(E.filter (x < ·)).min' h)} else ∅

def failed (J t : ℕ) (e : Fin (C J t) → ℤ) : Finset (ℚ × ℚ) :=
  (gaps (cutMarks J t e)).filter fun d =>
    1/(b t:ℚ) ≤ d.1 ∧ d.2 ≤ (b t:ℚ) ∧ passAt J t e d.2 = false

/-- Only the left endpoint of the whole scan is not included in a gap.
The individual endpoint tests can be recovered using passAt. -/
def failedRatio (J t : ℕ) (e : Fin (C J t) → ℤ) : ℚ :=
  ∏ d ∈ failed J t e, d.2/d.1

end Disk.Binary
