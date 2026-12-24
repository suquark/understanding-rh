import Tests.Support.BinaryOutput
import Tests.Support.PositionSums
import Tests.Support.Move
import Supplement.Sector.Enumeration
import RH.RampMainSingle
import RH.RampWitness
import Lean.Compiler.IR

/-! Standalone runtime checks for ordinary RH and the rational witness. Run from the
project root with the external function inventory in inventory/externals.tsv.
No proof imports the tests. The large assignment space is never evaluated. -/

open Lean
namespace Disk.Binary.Runtime

private def toyPrimes : Finset Nat.Primes := {⟨2,by decide⟩,⟨3,by decide⟩}

#guard period toyPrimes == 36
#guard growth toyPrimes == 3359232
#guard period ∅ == 1 && growth ∅ == 1
#guard belowPow 0 (1/3) && !(belowPow 0 1)
#guard belowPow 4 (159/10) && !(belowPow 4 16) && !(belowPow 4 (161/10))

/- The sole candidate prime set at t=0 is empty. This is an isolated
unit test of the endpoint and interval code, outside the theorem range. -/
private def emptyShift : Fin (C 1 0) → ℤ := fun _ => 0
#guard passAt 1 0 emptyShift 1
#guard marks 1 0 emptyShift == ∅
#guard rationalPrimes 1 0 emptyShift 1 == ∅
#guard checkShift 1 0 emptyShift
#guard checkScale 1 0
#guard Intervals.gridTable 1 0 emptyShift 1 == {(1,2)}
#guard Intervals.gridPair 1 0 emptyShift 1 ⟨0, by decide⟩ == (1,2)

#guard firstWitness 1 0 emptyShift 1 1 == some 1
#guard firstWitness 1 0 emptyShift 1 (1/2) == none

-- The largest complete power of 5/4 below 2 is its third power.
#guard binCount (1/4) (by norm_num) 1 == 3
#guard binCount (1/4) (by norm_num) 0 == 0
#guard binAnswers 1 0 emptyShift (1/4) (by norm_num) == []
#guard binFailures 1 0 emptyShift (1/4) (by norm_num) == ∅
#guard requestedJ (1/4) == 100000
#guard requestedJ (1/10000) == 260000
-- Here ε = 1/4 and N = 1 are legal. Compute the actual exponent.
-- Its binary expansion has 172 bits. Do not try to materialize its power of two.
#guard explicitPower (1/4) 1 == 200100 * (4*C₀ + 1)
#guard explicitPower (1/4) 1 == 4569476212967401155196208359789503628643001591598500

/- In [9/7,4/3], only 7, 11, 13 can satisfy 9 < s*p ≤ 18.
At the left endpoint 7 is absent. Compare both endpoints by integer
powers with threshold 8/5. The interior sample 55/42 has exactly the
same primes as the right endpoint. -/
private def p7 : Nat.Primes := ⟨7,by decide⟩
private def p11 : Nat.Primes := ⟨11,by decide⟩
private def p13 : Nat.Primes := ⟨13,by decide⟩

private def present (s : ℚ) : Finset Nat.Primes :=
  ({p7,p11,p13} : Finset Nat.Primes).filter fun p => 9 < s*p.val ∧ s*p.val ≤ 18

private def endpointTest (s : ℚ) : Bool :=
  let P := present s
  decide (5 ^ period P * growth P ≤ 8 ^ period P)

private def probes := probePoints {18/17,9/7,18/13} (9/7) (4/3)
#guard probes == {9/7,4/3}
#guard 55/42 ∉ probes
#guard present (55/42) == present (4/3)
#guard present (18/13) == {p7,p11,p13}
#guard present (7/5) == {p7,p11}
#guard present (9/7) == {p11,p13}
#guard present (55/42) == {p7,p11,p13}
#guard probes.filter (fun s => endpointTest s = true) == {9/7}
#guard firstTrue probes endpointTest == some (9/7)


end Disk.Binary.Runtime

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

namespace RampWindow.Wide.Runtime

-- The left endpoint is excluded and the right endpoint is included.
private def p2 : Nat.Primes := ⟨2,by decide⟩
private def p3 : Nat.Primes := ⟨3,by decide⟩
private def p5 : Nat.Primes := ⟨5,by decide⟩
private def p7 : Nat.Primes := ⟨7,by decide⟩
private def p11 : Nat.Primes := ⟨11,by decide⟩

#guard block 2 2 == ∅ && block 2 3 == {p3}
#guard block 1 5 == {p2,p3,p5} && block 5 11 == {p7,p11}
#guard block 6 10 == {p7} && block 6 11 == {p7,p11}
#guard block ⌊(2:ℚ)⌋₊ ⌊(5:ℚ)⌋₊ == {p3,p5}
#guard block ⌊(199/100:ℚ)⌋₊ ⌊(501/100:ℚ)⌋₊ == {p2,p3,p5}
#guard primeProduct 5 11 == 77 && primeProduct 7 10 == 1
#guard checkCell 2 1 2 && !checkCell 3 1 2
#guard scan 2 4 16 1 && !scan 2 4 8 1
#guard M 1 0 == 32 && offset 1 0 == 6
#guard offset 1 1 == 319 && M 1 1 == 32*(2^106)*(2^104)
#guard [318,319,320,321].map (unit 1 1) == [1,1,2,4]
#guard left 1 1 320 == 2^(320-104)
#guard depth 1 1 == 114 + Disk.Binary.extra

example (J t H : ℕ) :
    test J t H = scan (Disk.Binary.m J t) (M J t) (unit J t H) (depth J t) := rfl

private def firstAt (start : ℕ) (ok : ℕ → Bool) (h : ∃ k, ok (start+k) = true) :=
  start + Nat.find h

example (J t : ℕ) :
    spacing J t = firstAt (20*J*t) (test J t) (succeeds J t) := rfl

private def trial (H : ℕ) := if H < 4 then scan 2 3 (2^H) 1 else true
#guard [0,1,2,3].map trial == [false,false,true,false]
#guard firstAt 0 trial ⟨4,by rw [trial,ite_eq_right (by decide)]⟩ == 2
#guard firstAt 1 trial ⟨3,by rw [trial,ite_eq_right (by decide)]⟩ == 2
#guard firstAt 2 trial ⟨2,by rw [trial,ite_eq_right (by decide)]⟩ == 2
#guard firstAt 3 trial ⟨1,by rw [trial,ite_eq_right (by decide)]⟩ == 4
-- No monotonicity of the passing test is assumed.
#guard firstAt 0 (fun i => decide (i=1 ∨ i=4)) ⟨4,by decide⟩ == 1
#guard firstAt 2 (fun i => decide (i=1 ∨ i=4)) ⟨2,by decide⟩ == 4

end RampWindow.Wide.Runtime

namespace RampWindow.Tests
open RampWindow.Wide

private def mask (m r : ℕ) : ℕ :=
  r.fold (fun i _ v => if checkCell m (i+1) r then v+2^i else v) 0

private def actual := (List.range 15).flatMap fun r =>
  (List.range 8).map fun m => mask (m+1) (r+2)

#guard actual == [
  3, 3, 2, 2, 2, 2, 2, 2,
  7, 7, 6, 6, 6, 6, 6, 6,
  15, 8, 8, 8, 8, 8, 8, 8,
  31, 30, 24, 24, 24, 24, 24, 24,
  63, 40, 32, 32, 32, 32, 32, 32,
  127, 126, 120, 120, 120, 104, 104, 104,
  255, 184, 160, 160, 160, 160, 128, 128,
  511, 288, 256, 256, 256, 256, 256, 256,
  1023, 512, 512, 512, 512, 512, 512, 512,
  2047, 1976, 1920, 1792, 1792, 1792, 1792, 1792,
  4095, 2848, 2816, 2560, 2560, 2560, 2560, 2560,
  8191, 8184, 8096, 8064, 7936, 7936, 7936, 7936,
  16383, 12256, 12032, 12032, 11008, 10752, 10752, 10752,
  32767, 20384, 18944, 18944, 16896, 16384, 16384, 16384,
  65535, 35584, 32768, 32768, 32768, 32768, 32768, 32768]

private def meshes := (List.range 3).flatMap fun n =>
  (List.range 4).flatMap fun w =>
    (List.range 3).map fun m =>
      (8:ℕ).fold (fun i _ v => if scan (m+2) (w+1) (i+1) (n+1) then v+2^i else v) 0
#guard meshes == [
  105, 0, 0, 182, 176, 16,
  60, 4, 0, 116, 4, 4,
  32, 0, 0, 148, 0, 0,
  52, 0, 0, 84, 0, 0,
  32, 0, 0, 144, 0, 0,
  52, 0, 0, 80, 0, 0]

run_cmd Lean.logInfo "Checked 1080 cells and 288 meshes against independent interval products."
end RampWindow.Tests

namespace Disk.Binary.GapRuntime
open Finset RampWindow.Wide
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart (Table)

-- Each cell i has two marks cut i p 0 and cut i p 1 for p.
-- Use the right endpoint of each gap, including a mark shared by two cells.
private def sampleMarks {n : ℕ} (P : Finset Nat.Primes)
    (cut : Fin n → Nat.Primes → ℕ → ℚ) : Finset ℚ :=
  (((univ : Finset (Fin n)) ×ˢ P) ×ˢ ({0,1} : Finset ℕ)).image
    fun ((i,p),a) => cut i p a

private def sampleHits {n : ℕ} (P : Finset Nat.Primes)
    (cut : Fin n → Nat.Primes → ℕ → ℚ) (s : ℚ) : Finset Nat.Primes :=
  P.filter fun p => ∃ i, cut i p 0 < s ∧ s ≤ cut i p 1

private def samplePass (m : ℕ) (P : Finset Nat.Primes) : Bool :=
  decide (growth P ^ m ≤ (2^m * m^32) ^ period P)

private def sampleFailed (a : ℕ) (E : Finset ℚ) (ok : ℚ → Bool) : Table :=
  (gaps (insert (1/(a:ℚ)) (insert (a:ℚ) E))).filter fun d =>
    1/(a:ℚ) ≤ d.1 ∧ d.2 ≤ (a:ℚ) ∧ ok d.2 = false

private def rescale (x : ℕ) (D : Table) : Table :=
  D.image fun d => (d.1/x,d.2/x)

section
variable {J t : ℕ} (e : Fin (C J t) → ℤ)

private def actual (i : Fin (C J t)) (p : Nat.Primes) (a : ℕ) :=
  endpoint J t (e i) (i.val+a) p

example : marks J t e = sampleMarks (primes J t) (actual e) := rfl
example (s : ℚ) : rationalPrimes J t e s = sampleHits (primes J t) (actual e) s := rfl
example (s : ℚ) : passAt J t e s = samplePass (m J t) (rationalPrimes J t e s) := rfl
example : failed J t e = sampleFailed (b t) (marks J t e) (passAt J t e) := rfl
example : gapTable e = rescale (X J t) (failed J t e) := rfl
end

private def p2 : Nat.Primes := ⟨2,by decide⟩
private def p3 : Nat.Primes := ⟨3,by decide⟩
private def p5 : Nat.Primes := ⟨5,by decide⟩
private def p7 : Nat.Primes := ⟨7,by decide⟩
private def P : Finset Nat.Primes := {p2,p3,p5,p7}
private def cut (i : Fin 2) (p : Nat.Primes) (a : ℕ) : ℚ :=
  ([2,10,14].getD (i.val+a) 0 : ℚ)/p.val
private def hits := sampleHits P cut
private def E := sampleMarks P cut
private def lost := sampleFailed 3 E (fun s => samplePass 1 (hits s))

-- Scan 2 < sp ≤ 10 or 10 < sp ≤ 14. At s=2, the primes 5 and 7
-- hit their respective right endpoints. Immediately after 2, only 7 exits.
#guard E == {2/7,2/5,2/3,1,10/7,2,14/5,10/3,14/3,5,7}
#guard hits (2/3) == {p5,p7} && hits 1 == {p3,p5,p7}
#guard hits (10/7) == P && hits 2 == P && hits (15/7) == {p2,p3,p5}
#guard !(samplePass 1 P) && samplePass 1 {p2,p3,p5}
#guard lost == {(2/3,1),(1,10/7),(10/7,2)}
#guard (∏ d ∈ lost, d.2 / d.1) == (3:ℚ)
#guard rescale 2 lost == {(1/3,1/2),(1/2,5/7),(5/7,1)}
-- Clamp to the legal domain. Every gap fails here, including the last.
#guard sampleFailed 2 {1/4,1,4} (fun _ => false) == {(1/2,1),(1,2)}
#guard sampleFailed 2 {1/4,1,4} (fun _ => true) == ∅
#guard sampleFailed 1 E (fun _ => false) == ∅
#guard gaps ∅ == ∅ && gaps {3} == ∅
#guard gaps {7/3,1,2,2,5/2} == {(1,2),(2,7/3),(7/3,5/2)}

private def zeroShift : Fin (C 1 0) → ℤ := fun _ => 0
#guard cutMarks 1 0 zeroShift == {1}
#guard failed 1 0 zeroShift == ∅ && failedRatio 1 0 zeroShift == 1
#guard gapTable zeroShift == ∅
end Disk.Binary.GapRuntime

namespace UniformDigits.LengthCheck

-- Keep the actual position threshold test.
#guard [16,127,128,255].map (OneParameters.choose 2 2 2) == [1,1,16,16]

-- These are separate tests. Never pass the exponent of a production
-- instance to count. For k=2 the 16 rows use 2^10 symmetric shifts.
#guard [0,1].map OnePeriod.exponentAt == [0,64]
#guard [0,1,2,3].map OnePeriod.count == [4,32,16384,17592186044416]

-- All positions use T = B^3000 and k = (2T)^6.
example (B : ℕ) :
    OnePeriod.exponentAt B = 64 * B^18000 := by
  unfold OnePeriod.exponentAt
  ring

example (k : ℕ) : OnePeriod.count k = 2^((2^k+1 : ℕ).choose 2 + 2^k) := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  rfl

example (v : BinaryCompute.Params) :
    OnePeriod.block v = OnePeriod.count (OnePeriod.exponentAt ((v.N-v.m+v.P+1)^40)) := rfl

-- All even square-free monomials in two variables. Both translations
-- disappear on projection, and the two local terms test both indices.
section
open BinaryExplicit.Comm
private def strings : List (H (Fin 2)) :=
  [![false,false], ![true,false], ![false,true], ![true,true]]
private def evenRows := strings.filter (fun x => mass x == 0)
#guard evenRows.length == 2
#guard evenRows.all fun s => evenRows.all fun t =>
  (List.finRange 2).all fun j =>
    (∑ x : H (Fin 2), inc x s * inc t (turn j x)) == (if s == t then 1 else 0) &&
    (List.finRange 2).all fun i =>
      (∑ x : H (Fin 2), v x i * pass s t j x) == (if i == j && s == t then 1 else 0)
end

-- Supply the selected length without computing a production instance.
private def assignments (v : BinaryCompute.Params) := Whole.enumerate v (OnePeriod.block v)
private def outputs (v : BinaryCompute.Params) := Whole.y v (OnePeriod.block v)
private def listing (v : BinaryCompute.Params) := Whole.End.listing v (OnePeriod.block v)
end UniformDigits.LengthCheck

namespace UniformDigits.SignalCheck
open BinaryCompute
open UniformDigits.BinomialRead

-- One sum supplies the positive first bits on the left and the negative
-- first bits on the right. Ranks 0, 3 and 6 are omitted here.
private def totals (l : Fin 2) : ZMod 4 := if l = 0 then 3 else 1
private def masks : Fin 7 → Fin 2 → ZMod 4 :=
  leaves totals (fun i l => if l = 0 then ![1,1,0,3,2,0] i else ![3,2,0,1,3,0] i)
private def xs (l : Fin 2) : Fin 4 → ZMod 2 :=
  if l = 0 then ![1,0,1,1] else ![0,1,1,0]
private def terms (l : Fin 2) (i : Fin 7) :=
  let bits : Fin 7 → ZMod 2 := ![0,xs l 0,xs l 1,0,xs l 2,xs l 3,0]
  Seed.masked 4 (bits i) (masks i l)
private def column (l : Fin 2) := ∑ i, terms l i
#guard (List.finRange 7).map (terms 0) == [0,5,1,0,7,6,0]
#guard (List.finRange 7).map (terms 1) == [0,3,6,0,5,3,0]
#guard column 0 == 19 && column 1 == 17
#guard (List.finRange 2).all fun l =>
  (column l : ZMod 4) == totals l && (List.finRange 7).all fun i =>
    column l - ∑ j ∈ Finset.univ.erase i, terms l j == terms l i

-- Every possible total and every triple of other labels at modulus four.
#guard (List.range 256).all fun k =>
  let t : ZMod 4 := (k % 4 : ℕ)
  let f : Fin 3 → ZMod 4 := fun i => ((k / 4^(i.val+1)) % 4 : ℕ)
  let a := leaves t f
  (∑ i, a i) == t && (List.finRange 2).all fun l =>
    ((∑ i, Seed.masked 4 (xs l i) (a i) : ℤ) : ZMod 4) == t &&
    ((∑ i, Seed.masked 8 (xs l i) (a i) : ℤ) : ZMod 4) == t

-- A row for [l,r] reaches all bits of an auxiliary integer. The
-- rising line starts at the dilated left endpoint, the descending
-- line keeps the common right endpoint. Compute both over the rationals.
private def leftQ (l : ℚ) (j : ℕ) := (2:ℚ)^j*l
private def rightQ (r : ℚ) (e : ℕ) := (2:ℚ)^(e-1)*r
private def tentQ (l r v h : ℚ) (e j : ℕ) (x : ℚ) :=
  min ((v+h)*x-h*leftQ l j) ((v-h)*x+h*rightQ r e)

private theorem site (A : Intervals) (k : A.Key) (j : ℕ)
    (l r v h : ℚ) (hl : A.l k = l) (hr : k.val.2 = r)
    (hv : A.v = v) (hh : A.h = h) :
    A.a j k = (leftQ l j : ℝ) ∧ A.R k = (rightQ r A.e : ℝ) ∧
    ∀ x : ℚ, (A.tent j k).W x = (tentQ l r v h A.e j x : ℝ) := by
  have ha : A.a j k = (leftQ l j : ℝ) := by
    rw [Intervals.a, hl, leftQ]
    push_cast
    rfl
  have hR : A.R k = (rightQ r A.e : ℝ) := by
    rw [Intervals.R, hr, rightQ]
    push_cast
    rfl
  refine ⟨ha,hR,fun x => ?_⟩
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.W,A.front,A.back,
    Intervals.V,Intervals.U,hv,hh,ha,hR,tentQ]
  push_cast
  rfl

-- For one bit the original right endpoint need not equal twice the left.
#guard rightQ (7/4) 1 == 7/4 && leftQ 1 0 == 1
#guard [1,11/8,7/4].map (tentQ 1 (7/4) 1 4 1 0) == [1,23/8,7/4]
-- Three adjacent dilates join into a single interval [1,8].
#guard (List.range 3).map (leftQ 1) == [1,2,4] && rightQ 2 3 == 8
#guard (List.range 3).map (fun j => tentQ 1 2 1 4 3 j ((leftQ 1 j+8)/2)) == [37/2,17,14]
#guard (List.range 3).all fun j =>
  (List.range 521).all fun n =>
    let x := (n:ℚ)/40-1
    let a := leftQ 1 j
    let z := tentQ 1 2 1 4 3 j x
    z == 5*x - 4*max a (2*x-8) &&
      (decide (x ≤ z) == decide (a ≤ x ∧ x ≤ 8)) &&
      (decide (0 < z) == decide (4*a/5 < x ∧ x < 32/3)) &&
      tentQ 2 4 1 4 3 j (2*x) == 2*z

-- At the production slopes 32m and m^10, test both ends and the peak.
#guard tentQ 1 2 (32*2) (2^10) 1 0 1 == 64
#guard tentQ 1 2 (32*2) (2^10) 1 0 (3/2) == 608
#guard tentQ 1 2 (32*2) (2^10) 1 0 2 == 128

-- All output bits use this same profile, even at its corner.
private def outputQ (s x : ℚ) := min (x/4-s/64) (s/64)
private theorem output_site (H : ℕ) (s x : ℚ)
    (P : OAI.NumberTheory.Transcendence.Tensor.Plane)
    (hs : RampBand.seed H = (s:ℝ)) (hx : P 0 = (x:ℝ)) :
    (outputMask H).profile P = (outputQ s x : ℝ) := by
  rw [outputMask_apply,hs,hx,outputQ]
  push_cast
  rw [one_div,inv_mul_eq_div]
#guard [0,1/16,1/12,1/8,1/4,1].map (outputQ 1) == [-1/64,0,1/192,1/64,1/64,1/64]
#guard (List.range 361).all fun n =>
  let x := (n:ℚ)/240 - 1/4
  let z := outputQ 1 x
  (decide (x/16 ≤ z) == decide (1/12 ≤ x ∧ x ≤ 1/4)) &&
    (decide (0 < z) == decide (1/16 < x)) && outputQ 2 (2*x) == 2*z

-- Compare integer binomial values with the corresponding bits. The
-- negative case uses binom(-a-1,k)=(-1)^k binom(a+k,k).
private def chooseQ (z : ℤ) (k : ℕ) : ℤ :=
  match z with
  | .ofNat n => n.choose k
  | .negSucc n => (-1:ℤ)^k*((n+k).choose k:ℤ)

private theorem chooseQ_eq (z : ℤ) (k : ℕ) : chooseQ z k = Ring.choose z k := by
  cases z with
  | ofNat n => rw [chooseQ,Int.ofNat_eq_natCast,Ring.choose_natCast]
  | negSucc n =>
    rw [chooseQ,Int.negSucc_eq,Ring.choose_neg]
    rw [show ((n:ℤ)+1+(k:ℤ)-1) = ((n+k:ℕ):ℤ) by push_cast;ring,
      Ring.choose_natCast,Units.smul_def,Int.coe_negOnePow_natCast]
    simp

#guard [0,1,2,3,4].map (chooseQ (-3)) == [1,-3,6,-10,15]
#guard (List.range 97).all fun i =>
  let z := (i:ℤ)-48
  (List.range 6).all fun j => chooseQ z (2^j) % 2 == (z / 2^j) % 2
end UniformDigits.SignalCheck


/-! Print the sites of the three pieces as lists of rational pairs.
The two walls share one normalisation and the same two tip formulas.
Taking the image as a finite set allows coincidences among the tips. -/
namespace UniformDigits.Weight.Table.Triple
open BinaryChoice (Geometry normal lo hi)
open BinaryCompute (Params Slot indices xRank yRank)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
abbrev Site := ℚ × ℚ

/-- Write −L w ± 2 Z (−w₂,w₁), where w has maximum coordinate of
absolute value 1 for every nonzero normal p. -/
def tips (L Z : ℚ) (p : Site) : List Site :=
  let c := (max |p.1| |p.2|)⁻¹
  let x := c * p.1
  let y := c * p.2
  [(-L*x + 2*Z*(-y),-L*y + 2*Z*x),(-L*x - 2*Z*(-y),-L*y - 2*Z*x)]

/-- At β and then α, list the two separate pairs of tips for each cut. -/
def enumerate (L Z a b : ℚ) (k : Fin 4) : List Site :=
  let x : Site := (-a,1)
  let y : Site := (-b,1)
  match k with
  | 0 => tips L Z y
  | 1 => tips L Z (-y)
  | 2 => tips L Z x
  | 3 => tips L Z (-x)

noncomputable section
open scoped Classical

def lift (p : Site) : Plane := !₂[(p.1:ℝ),(p.2:ℝ)]
def image (ps : List Site) : Finset Plane := (ps.map lift).toFinset

def sites {D : OneBox.Layout} (G : Geometry D) (k : Fin 4) :=
  match k with
  | 0 => G.down 0 (hi G.fan)
  | 1 => G.up 0 (hi G.fan)
  | 2 => G.down 0 (lo G.fan)
  | 3 => G.up 0 (lo G.fan)

private theorem lift_neg (p : Site) : lift (-p) = -lift p := by
  ext i
  fin_cases i <;> simp [lift]

private theorem image_tips (L Z : ℚ) (p : Site) :
    image (tips L Z p) = BinaryChoice.tips L Z (lift p) := by
  let c := (max |p.1| |p.2|)⁻¹
  let x := c * p.1
  let y := c * p.2
  let w := BinaryChoice.normalScale (lift p) • lift p
  have a : lift (-L*x + 2*Z*(-y),-L*y + 2*Z*x) =
      -(L:ℝ) • w + (2*(Z:ℝ)) • BinaryChoice.transverse w := by
    ext i
    fin_cases i <;> simp [lift, x, y, c, w, BinaryChoice.normalScale, BinaryChoice.transverse]
  have b : lift (-L*x - 2*Z*(-y),-L*y - 2*Z*x) =
      -(L:ℝ) • w - (2*(Z:ℝ)) • BinaryChoice.transverse w := by
    ext i
    fin_cases i <;> simp [lift, x, y, c, w, BinaryChoice.normalScale, BinaryChoice.transverse]
  change image [(-L*x + 2*Z*(-y),-L*y + 2*Z*x),(-L*x - 2*Z*(-y),-L*y - 2*Z*x)] = _
  simp only [image, List.map_cons, List.map_nil, a, b]
  simp [BinaryChoice.tips, w]

theorem image_enumerate {D : OneBox.Layout} (G : Geometry D)
    (f : D.layout.Fan) (hq : D.q = 2) (b₀ : Bool)
    (dir : G.forward = b₀) (face : G.fan = if b₀ then f else BinaryChoice.Order.reverse f)
    (L Z a b : ℚ)
    (hL : (L:ℝ) = G.out 0) (hZ : (Z:ℝ) = OneFan.strength D 0)
    (ha : (a:ℝ) = lo f) (hb : (b:ℝ) = hi f) (k : Fin 4) :
    image (enumerate L Z a b (if b₀ then k else Fin.rev k)) = sites G k := by
  have hn (u : ℚ) : lift (-u,1) = normal u := by simp [lift,normal]
  cases b₀ <;> fin_cases k <;>
    simp only [Bool.false_eq_true,↓reduceIte,Fin.rev,Nat.reduceAdd,Nat.reduceSub,enumerate, image_tips, lift_neg, hn, ha, hb, hL, hZ,
      sites, Geometry.down, Geometry.up,dir,face,BinaryChoice.Order.move_true,
      BinaryChoice.Order.move_false,BinaryChoice.Order.reverse_lo _ hq,
      BinaryChoice.Order.reverse_hi _ hq,neg_neg]

end

set_option exponentiation.threshold 6000

private def mark (B i : ℕ) : ℚ :=
  if i ≤ BinaryCompute.nx B then
    (i - (BinaryCompute.nx B:ℚ))/(B:ℚ)^250 - 1/(B:ℚ)^200
  else
    (i - (BinaryCompute.nx B:ℚ) - 1)/(B:ℚ)^250 + 1/(B:ℚ)^200

/-- Measure both slopes from the two nearest endpoints.
The same fractions apply to every pair of bins at this digit. -/
def slopes (v : Params) (sign : Bool) (s : Slot v) : ℚ × ℚ :=
  let i := (xRank v sign (indices v s).1).val
  let j := (yRank v sign (indices v s).2).val
  let a := mark v.B i
  let d := mark v.B (j-1) - a
  let t := 1 - 1 / (v.q:ℚ)
  let e := 2 * (1 / (v.B:ℚ)^12)
  (a+(t-e)*d, a+(t+e)*d)

/-- The two signs have the same angular ranges. The slot number
selects the same pair of bins for both signs. Exchanging the inputs reverses the four physical records. -/
def onSlot (v : Params) (sign : Bool) (s : Slot v) (k : Fin 4) : List Site :=
  let ab := slopes v sign s
  enumerate (outLength v 0) (v.B^5000 : ℕ) ab.1 ab.2 (if sign then k else Fin.rev k)

private theorem cast_mark (v : Params) (i : ℕ) :
    (mark v.B i:ℝ) = BinaryChoice.mark v i := by
  unfold mark BinaryChoice.mark
  split <;> simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_pow]

theorem image_onSlot (v : Params) (sign : Bool) (s : Slot v) (k : Fin 4) :
    image (onSlot v sign s k) = sites (geo v sign s) k := by
  unfold onSlot
  have hq : (BinaryChoice.layout v).q = 2 := by
    change ((v.q:ℤ):ℝ) = 2
    rw [Int.cast_natCast,v.binary]
    norm_num
  refine image_enumerate _ (BinaryChoice.fan v sign (indices v s).1 (indices v s).2)
    hq sign rfl rfl _ _ _ _ ?_ ?_ ?_ ?_ _
  · rw [Rat.cast_natCast]
  · rw [Rat.cast_natCast,Nat.cast_pow]; rfl
  all_goals
    simp only [slopes, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow, cast_mark, lo, hi,
      Boxes.Layout.Fan.slope, OneBox.Layout.lowerFrac, OneBox.Layout.upperFrac,
      BinaryChoice.fan, BinaryChoice.bin, ite_eq_left (BinaryChoice.x_mid v sign _),
      ite_eq_left (BinaryChoice.y_mid v sign _)]
    rfl

end UniformDigits.Weight.Table.Triple

namespace UniformDigits.Weight.Runtime
open OneCompute OnePolynomial Finset

/- Supply m, h, ν and j explicitly for the two small integer examples.
The equality below checks the computation against the program for each
admissible parameter set. No small instance of its size hypotheses is used. -/
private structure Sample where
  m : ℕ
  h : ℕ
  ν : ℕ
  j : ℕ
  w : Input
  t : Fan

namespace Sample
variable (a : Sample)
private def gamma : ℤ := 2 ^ a.ν
private def expo := a.ν * r a.m a.h
private def den : ℤ := 2 ^ a.expo
private def S (n : ℕ) : ℤ :=
  if n = 0 then a.w.y else if n < r a.m a.h then (a.w.pick (n-1) : ℤ) else 0

private def C (n : ℕ) : ℤ :=
  (∑ i ∈ range n, OneCompute.choose n i * (-(a.gamma*a.w.x + a.w.A))^(n-i) * a.S i) +
    a.S n

private def V (n : ℕ) : ℤ :=
  ∑ k ∈ range a.h, OneCompute.choose n k * (a.w.A : ℤ)^k * a.C (n-k)

private def gain : ℤ :=
  let W := weights a.m a.h
  ∑ n ∈ Ico (K a.m a.h) (r a.m a.h + 1), OneCompute.read W n * a.gamma ^ (r a.m a.h - n) *
    (a.S n + factor a.m a.h a.w.x n * a.V n)

private def u : ℤ := a.w.pick (r a.m a.h - 1)
private def src : ℤ := a.gain - a.den * a.w.x * a.w.y
private def xy : ℤ := a.w.x * a.w.y

private def answer : Answer :=
  Program.finish a.j a.expo a.xy a.src (Program.f a.t) (a.u - (picks a.t 1).left)

private theorem agrees (p : OneParameters.Input) (w : Input) (t : Fan) :
    answer ⟨p.m,p.h,p.ν,p.j,w,t⟩ = Program.run p w t := rfl

private theorem agrees_leaf (p : OneParameters.Input) (w : Input) (t : Fan) (k : Fin 3) :
    triple (w.x*w.y) (picks t 0) k = Program.leaf p w t 0 k := rfl

private def parts := List.ofFn (triple a.xy (picks a.t 0))

private def cells (x : ℕ → ℤ) :=
  (List.range (r a.m a.h + 1)).map x
end Sample

private def early : Sample :=
  ⟨2,1,1,2,⟨true,true,1,[4,13]⟩,[Table.Triple.value 1 3 (0,4),⟨0,4⟩]⟩
private def late : Sample :=
  ⟨2,2,1,6,⟨true,true,1,[0,0,3,0,21]⟩,[Table.Triple.value 1 1 (0,1),⟨0,1⟩]⟩

#guard early.cells early.S == [1,4,0]
#guard early.cells early.C == [1,1,-15]
#guard early.cells early.V == early.cells early.C
#guard early.cells (BinomialRow.mix 3 early.C) == early.cells early.S
#guard (early.gain,early.u,early.src) == (15,13,11)
#guard early.parts == [4,-3,0]
#guard List.ofFn (triple early.xy (Table.Triple.value 1 2 (3,2))) == [-1,-1,3]
#guard cut early.src (picks early.t 1).left == (4,7)
#guard early.answer = ⟨[1,11],4,9,7⟩

-- A single term below, at and above the threshold 2Λ.
#guard Program.finish 2 2 1 (-13) 1 7 = ⟨[1,-13],1,7,-3⟩
#guard Program.finish 2 2 1 (-13) 1 8 = ⟨[1,-13],1,8,-4⟩
#guard Program.finish 6 2 1 (-13) 1 9 = ⟨[1,-13],1,9,-80⟩
#guard Program.digit 2 2 (-3) 7 == 1 && Program.correction 2 2 7 == -7
#guard Program.digit 2 2 (-4) 8 == -1 && Program.correction 2 2 8 == 0
#guard Program.digit 6 2 (-80) 9 == -1 && Program.correction 6 2 9 == -16

-- Two positive terms cross the threshold together. Rounding separately would give 4.
#guard
  let p := Program.finish 2 2 1 17 4 7
  let q := Program.finish 2 2 0 0 0 7
  Program.digit 2 2 (p.z+q.z) (p.e+q.e) == 2 && Program.correction 2 2 (p.e+q.e) == -6

#guard weights 2 2 == [0,0,0,10,-15,6]
#guard late.cells late.S == [1,0,0,3,0,0]
#guard late.cells late.C == [1,-3,9,-24,45,27]
#guard late.cells late.V == [1,-2,3,3,-51,252]
#guard late.cells late.V == late.cells (BinomialRow.part 1 2 late.C)
#guard late.cells (BinomialRow.mix 3 late.C) == late.cells late.S
#guard late.cells (BinomialRow.mix 2 late.V) == [1,0,-1,5,-3,-26]
#guard [3,4,5].map (delta 1 2 late.S) == [2,-3,-26]
#guard (late.gain,late.u,late.src) == (18,21,-14)
#guard late.parts == [1,0,0]
#guard cut late.src (picks late.t 1).left == (1,-15)
#guard late.answer = ⟨[1,-14],1,20,24⟩
#guard Program.digit 6 5 late.answer.z late.answer.e == 1 &&
    Program.correction 6 5 late.answer.e == -40
#guard Program.digit 6 5 (-late.answer.z) (-late.answer.e) == 1 &&
    Program.correction 6 5 (-late.answer.e) == -88

-- Interchanging only the last two choices gives a negative retained difference.
private def reversed : Sample :=
  ⟨2,1,1,2,⟨true,true,1,[4,4]⟩,[Table.Triple.value 1 3 (0,4),⟨0,13⟩]⟩
#guard reversed.answer = ⟨[1,11],4,-9,25⟩
#guard Program.digit 2 2 reversed.answer.z reversed.answer.e == 8 &&
    Program.correction 2 2 reversed.answer.e == -7

-- All four pairs of choices for T = L = 1.
#guard (List.finRange 2).all fun i => (List.finRange 2).all fun j =>
  let s := Table.Triple.value 1 1 (i,j)
  List.ofFn (triple (-1) s) == [(j.val:ℤ) - i.val, -1 - (j.val:ℤ), i.val]

-- With slopes 1/2 and 2 the two walls normalise in different coordinates.
#guard Table.Triple.enumerate 4 1 (1/2) 2 0 == [(3,-4),(5,0)]
#guard Table.Triple.enumerate 4 1 (1/2) 2 1 == [(-3,4),(-5,0)]
#guard Table.Triple.enumerate 4 1 (1/2) 2 2 == [(0,-5),(4,-3)]
#guard Table.Triple.enumerate 4 1 (1/2) 2 3 == [(0,5),(-4,3)]

end UniformDigits.Weight.Runtime

namespace UniformDigits.Whole.Runtime
open BinaryCompute

/- Run one lane after the raw table is evaluated. Leaving the index set
and the two exponents free lets us use the same operations on small data. -/
private structure Observation where
  u : ℤ
  v : ℤ
  k : ℤ
  y : ℤ
  deriving BEq, Repr

private def observe {ι : Type} [Fintype ι] (N w : ℕ)
    (z : ι → ℤ) (a : ι → ZMod (2^N)) : Observation :=
  let u := (∑ j, ((a j).val : ℤ)) % 2^N
  let v := (∑ j, (((z j : ZMod (2^N)) - a j).val : ℤ)) % 2^N
  ⟨u,v,((∑ j, z j) - v)/2^w,u%2^w⟩

private theorem observe_eq (v : Params) (n : ℕ) (l : Fin n) (i : Assign v n) :
    observe v.N (v.m+v.a) (fun j => z v n j l (proj v n j i)) (fun j => (i j).2 l) =
      ⟨U v n l i,V v n l i,k v n l i,y v n l i⟩ := rfl

private def update (j : ℕ) (A o b : ℤ) : ZMod 2 :=
  ((A / 2^j : ℤ) : ZMod 2) + (o : ZMod 2) - ((b / 2^j : ℤ) : ZMod 2)

private theorem update_eq (v : Params) (n : ℕ) (j : Index v) (e : Assign v n) (l : Fin n) :
    update j.val (before v n j.val e l) (o v n j l (proj v n j e)) (uPlus v n j l (e j)) =
      nextBit v n j e l := rfl

/- The two rows use opposite signs. Their complementary shares are
0 and 1010 modulo 1024. The quotient uses floor division even when
the dividend is negative. -/
open Weight.Runtime
private def total := early.answer.z - late.answer.z
private def c₂ := Weight.Program.digit 2 2 early.answer.z early.answer.e
private def c₆ := Weight.Program.digit 6 5 (-late.answer.z) (-late.answer.e)
private def E₂ := Weight.Program.correction 2 2 early.answer.e
private def E₆ := Weight.Program.correction 6 5 (-late.answer.e)
private def weighted := 4*c₂ + 64*c₆
private def errorSum := E₂ + E₆
private def obs := observe 10 3 ![early.answer.z,-late.answer.z] ![7,1014]

#guard (c₂,c₆,E₂,E₆) == (2,1,-1,-88)
#guard (total,weighted,errorSum) == (-17,72,-89)
#guard total == weighted + errorSum
#guard obs == ⟨1021,1010,-129,5⟩
#guard (obs.u + obs.v)%1024 == total%1024
#guard obs.y == total - obs.v - 8*obs.k
#guard (obs.u + obs.v)%4 == errorSum%4
#guard obs.u == (8*obs.k+obs.y)%1024
run_cmd do
  for a in [early,late] do
    logInfo m!"j={a.j} G={a.gain} uβ={a.u} uα={(UniformDigits.OneCompute.picks a.t 1).left} f={a.answer.f} e={a.answer.e} z={a.answer.z}"
  logInfo m!"signed c2={c₂} c6={c₆} E2={E₂} E6={E₆}"
  logInfo m!"Z={total} P={weighted} error={errorSum} S={obs.u} S'={obs.v} k={obs.k} y={obs.y}"

/- Figure 14. The prefix 6+8=14 gives a carry of one at bit 3.
The right share falls from 13 to 7, so the recorded bit becomes one. -/
private def rows : Fin 4 → ℤ := ![3,4,8,-24]
private def digits : Fin 4 → ℤ := ![3,2,2,0]
private def left (alt : Bool) : Fin 4 → ZMod 32 :=
  if alt then ![2,1,1,25] else ![2,1,27,25]
private def right (alt : Bool) (j : Fin 4) : ℤ :=
  ((rows j - left alt j : ZMod 32).val : ℤ)
private def adjust (alt : Bool) (i : Fin 4) : ℤ :=
  let h := (2 : ℤ)^(i.val+1)
  rows i - h*digits i - right alt i % h
private def term (alt : Bool) (i : Fin 4) : ℤ :=
  rows i - right alt i - adjust alt i

#guard (List.finRange 4).map (right false) == [1,3,13,15]
#guard (List.finRange 4).map (right true) == [1,3,7,15]
#guard observe 5 3 rows (left false) == ⟨23,0,-2,7⟩
#guard observe 5 3 rows (left true) == ⟨29,26,-5,5⟩
#guard (List.finRange 4).map (term false) == [6,8,8,0]
#guard (List.finRange 4).map (term true) == [6,8,16,0]
#guard update 3 14 2 (right false 2) == 0
#guard update 3 14 2 (right true 2) == 1

-- Each column encodes one whole word. Reconstruct it from K, the
-- two high remainder bits and the sum of the corrections.
#guard [false,true].all fun alt =>
  let out := observe 5 3 rows (left alt)
  let a := ∑ i, term alt i
  let c := ∑ i, adjust alt i
  let hi := out.y / 2
  (a,c,hi) == (if alt then (30,-65,2) else (22,-63,3)) &&
    8*out.k+out.y-c == (if alt then 30 else 54) &&
    a % 32 == (8*out.k+out.y-c)%32 && c % 2 == out.y % 2 &&
    a/2 == (4*out.k+hi-c/2)%16 &&
    (List.finRange 4).all fun i =>
      let j := i.val + 1
      let h := (2:ℤ)^j
      let partialSum := ∑ k : Fin 4, if k < i then term alt k else 0
      let bit := update j partialSum (digits i) (right alt i)
      term alt i % h == 0 && bit == ((a/h : ℤ) : ZMod 2) &&
        bit - ((partialSum/h:ℤ):ZMod 2) + ((right alt i/h:ℤ):ZMod 2) == (digits i:ZMod 2)

-- Every pair of independent choices is recovered by subtracting the
-- two right shares from the two signed rows, before taking any sum.
#guard (List.range 64).all fun a => (List.range 64).all fun b =>
  let x := (7:ZMod 64) - a
  let y := (-24:ZMod 64) - b
  (7-x,-24-y) == ((a:ZMod 64),(b:ZMod 64))

-- Test 63 signed totals and 64 possible sums of the left shares.
-- The first row is fixed. The second can wrap around in either sum.
#guard (List.range 63).all fun t => (List.range 64).all fun u =>
  let z := (t:ℤ) - 31
  let r := observe 6 3 ![7,z-7] ![19,(u:ZMod 64)-19]
  r.u == (u:ℤ) && r.v == (((z:ZMod 64) - (u:ZMod 64)).val:ℤ) &&
    r.y == z - r.v - 8*r.k && decide (0 ≤ r.y ∧ r.y < 8) &&
    r.u == (8*r.k+r.y)%64

-- Independently vary a signed prefix, the coefficient, correction
-- and right share. A new summand cannot alter a lower bit.
#guard (List.range 32).all fun t => (List.range 7).all fun c =>
  (List.range 8).all fun e => (List.range 16).all fun b =>
    let A := (t:ℤ)-16
    let o := (c:ℤ)-3
    let E := (e:ℤ)-4
    let u := (E + 8*o - b) % 32
    let next := A + u - E + b%8
    next%8 == A%8 && update 3 A o b == ((next/8:ℤ):ZMod 2)

end UniformDigits.Whole.Runtime

/- Check emitted IR reachable from numerical entry points. The old program
may be present in an imported file, so exclusions apply to actual calls.
Process the assignment and residue operations separately from the proofs
that use their outputs. -/
namespace Disk.Binary.Runtime
open UniformDigits OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  unless allowed[0]? == some "name" do throwError "bad external inventory"
  let integer := [``checkScale, ``checkLong, ``checkShift, ``shifts, ``C₀, ``extra, ``marks,
    ``passAt, ``rationalPrimes, ``endpoint, ``period, ``growth, ``belowPow,
    ``cutMarks, ``gaps, ``failed, ``failedRatio]
  let witness := [``requestedJ, ``requestedA, ``explicitPower, ``explicitX, ``explicitAnswers,
    ``binCount, ``binWitness, ``binFailures, ``binAnswers, ``probePoints, ``firstTrue, ``firstWitness]
  let wide := [``RampWindow.Wide.M, ``RampWindow.Wide.offset, ``RampWindow.Wide.left,
    ``RampWindow.Wide.unit, ``RampWindow.Wide.depth, ``RampWindow.Wide.right, ``RampWindow.Wide.block,
    ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.checkCell, ``RampWindow.Wide.row,
    ``RampWindow.Wide.scan, ``RampWindow.Wide.test, ``RampWindow.Wide.spacing]
  let window := [``Intervals.start, ``Intervals.gridPair, ``Intervals.gridTable,
    ``RampWindow.Wide.gapTable, ``b, ``m, ``X, ``C, ``U] ++ wide
  let traceCalls := fun (root : Name) => do
    let mut reached : NameSet := {}
    let mut stack := #[root]
    while !stack.isEmpty do
      let j := stack.back!
      stack := stack.pop
      if reached.contains j then continue
      reached := reached.insert j
      let some code := IR.findEnvDecl env j | throwError "missing IR in {root} at {j}"
      for c in IR.collectUsedDecls env [code] do
        unless reached.contains c do stack := stack.push c
    return reached
  -- Verify the three calculations separately. A reduced-arity function
  -- is the same call after the compiler has erased its unused inputs.
  for (root,yes,no) in [
      (``Whole.k, [``Whole.dividend,``Whole.Z,``Whole.V,``Whole.uPlus,``Whole.rightLabel,``Int.ediv],
        [``Whole.U,``Whole.uMinus,``Whole.y]),
      (``Whole.y, [``Whole.U,``Whole.uMinus,``Int.emod],
        [``Whole.k,``Whole.Z,``Whole.V,``Whole.uPlus,``Int.ediv]),
      (``Whole.nextBit, [``Whole.before,``Whole.carry,``Whole.o,``Whole.upperBit,``Whole.scaled,``Whole.uPlus],
        [``Whole.k,``Whole.y,``Whole.U,``Whole.V,``Whole.uMinus,``Whole.digitTotal,``Whole.adjustment]),
      (``Whole.digitTotal, [``Whole.scaled,``Whole.o,``Whole.uPlus,``Int.ediv],
        [``Whole.k,``Whole.y,``Whole.U,``Whole.V,``Whole.adjustment]),
      (``Whole.adjustment, [``Whole.correctionAt,``Whole.err,``Whole.uPlus,``Int.emod],
        [``Whole.k,``Whole.y,``Whole.U,``Whole.V,``Whole.digitTotal])] do
    let reached ← traceCalls root
    let called := fun n => reached.contains n || reached.contains (n ++ `_redArg)
    for d in yes do unless called d do throwError "missing {d} in {root}"
    for d in no do if called d then throwError "unexpected {d} in {root}"
  for (root, expectMod, expectDiv) in [
      (``Weight.Program.run,false,false), (``Whole.Z,false,false),
      (``Whole.E,true,false), (``Whole.W,true,true)] do
    let reached ← traceCalls root
    unless reached.contains ``Weight.Program.finish && reached.contains ``Int.emod == expectMod &&
        reached.contains ``Weight.Program.correction == expectMod && reached.contains ``Int.ediv == expectDiv &&
        reached.contains ``Weight.Program.digit == expectDiv do
      throwError "wrong integer reduction path in {root}"
  let common := [``OnePeriod.block, ``OnePeriod.exponentAt, ``OnePeriod.count]
  -- In Lean 4.34.1 division by 2 lowers to Nat.shiftRight.
  let arithmetic := common ++ [``OneParameters.Input.N, ``OneParameters.Input.m,
    ``OneParameters.Input.b, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.shiftRight]
  let program := [``Disk.Binary.input, ``OneParameters.choose, ``OneParameters.Input.B,
    ``OneParameters.Input.h, ``BinaryCompute.atPosition, ``Weight.Table.rawTerms,
    ``Weight.Table.rawZero, ``Weight.Table.stageInput, ``Weight.Program.run, ``Weight.Program.finish,
    ``Weight.Program.correction, ``Weight.Program.digit,
    ``Weight.Program.value, ``Weight.Program.gain, ``Weight.Program.den, ``Weight.Table.initial,
    ``Weight.Program.input, ``Weight.Program.split, ``Weight.Program.S, ``Weight.Program.C,
    ``Weight.Program.firstEnd, ``Weight.Program.e, ``Weight.Program.f, ``Weight.Program.leaf,
    ``Weight.Program.subtotal, ``OneCompute.weights, ``OneCompute.cut, ``Weight.triple, ``Weight.Table.Triple.value,
    ``Weight.Program.prior, ``Weight.Budget.T, ``Weight.Budget.Tfinal, ``Weight.Budget.N]
  let fixed := [``LengthCheck.assignments, ``LengthCheck.outputs,
    ``LengthCheck.listing]
  let assignments := [``Whole.enumerate, ``Whole.End.encode, ``Whole.End.order, ``Whole.End.listing]
  let sums := [``Whole.Z, ``Whole.E, ``Whole.W]
  let split := [``Whole.U, ``Whole.V, ``Whole.dividend, ``Whole.k, ``Whole.y]
  let raw := [``Whole.o, ``Whole.z, ``Whole.err]
  let component := [``BinaryCompute.Seed.mask, ``BinaryCompute.Seed.component]
  let localShares := [``Whole.zLabel, ``Whole.rightLabel, ``Whole.uMinus, ``Whole.uPlus, ``Whole.upperBit,
    ``Whole.correctionAt, ``Whole.scaled, ``Whole.nextBit]
  let auxiliary := localShares ++ [``Whole.middle, ``Whole.splitHeight, ``Whole.adjustment, ``Whole.before,
    ``Whole.digitTotal, ``Whole.carry]
  let geometry := [``SignalCheck.leftQ, ``SignalCheck.rightQ, ``SignalCheck.tentQ,
    ``SignalCheck.outputQ, ``SignalCheck.chooseQ,
    ``SignalCheck.masks, ``SignalCheck.terms, ``SignalCheck.column, ``BinaryCompute.leaves,
    ``BinaryCompute.Seed.masked, ``Weight.Table.Triple.enumerate, ``Weight.Table.Triple.onSlot]
  let roots := integer ++ window ++ common ++ program ++ geometry ++ fixed ++
    assignments ++ sums ++ split ++ raw ++ auxiliary ++ component ++ [``BinaryCompute.Seed.signal]
  let retired := [`RampWindow.Blocks, `RampBand.firstFrom, `RampWindow.limit, `RampWindow.keptTable,
    `RampWindow.centerTable, `RampWindow.gapTable, `RampWindow.M, `RampWindow.count,
    `RampWindow.ratio, `RampWindow.origin, `RampWindow.edge, `RampWindow.row, `RampWindow.accepts,
    `RampWindow.test, `RampWindow.spacing,
    `RampWindow.Wide.between, `RampWindow.Wide.Valid, `RampWindow.Wide.Passed, `RampWindow.Wide.Net,
    `RampWindow.Wide.partialProduct, `RampWindow.Wide.bits, `RampWindow.Wide.rounded,
    `RampWindow.Wide.walk, `RampWindow.Wide.advance, `RampWindow.Wide.price,
    `RampWindow.Wide.room, `RampWindow.Wide.State, `RampWindow.Wide.span,
    `TentTable, `RampWindow.Wide.Runtime, `RampWindow.Tests, `Disk.Binary.GapRuntime,
    `Disk.Binary.Intervals.inside, `Disk.Binary.Intervals.kept,
    `Disk.Binary.Intervals.initialTable, `RampSingleBand.spacing, `RampSingleBand.scan, `RampSingleBand.test,
    `Disk.Binary.Sensor.accepts, `Disk.Binary.Sensor.sampleTest,
    `Disk.Binary.Sensor.fixedQ, `Disk.Binary.Sensor.scaleQ,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.limit,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.marks,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.nextMid,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.samples,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.ratio,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.hits,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ShiftTable.candidates,
    `UniformDigits.Whole.C, `UniformDigits.Whole.combine,
    `UniformDigits.Whole.reduceLabels, `UniformDigits.Whole.Prior,
    `UniformDigits.BinaryPeriod, `UniformDigits.OnePeriod.largest,
    `UniformDigits.OnePeriod.first, `UniformDigits.OnePeriod.trial,
    `UniformDigits.OnePeriod.answer, `UniformDigits.OnePeriod.decode,
    `UniformDigits.OneCompute.Answer.constant, `UniformDigits.OneCompute.Answer.error,
    `UniformDigits.Weight.Program.base, `UniformDigits.Weight.Program.last,
    `UniformDigits.OneCompute.build, `UniformDigits.OneCompute.four,
    `UniformDigits.OneCompute.full,
    `UniformDigits.OneCompute.run,
    `UniformDigits.OneCompute.zPair,
    `UniformDigits.TapeCompute.rowSource, `UniformDigits.TapeCompute.build, `UniformDigits.TapeCompute.supplied,
    `UniformDigits.Weight.Table.banks, `UniformDigits.Weight.Program.width,
    `UniformDigits.Tape.Program, `UniformDigits.TapeInverse.rows, `UniformDigits.Tape.Raw.high,
    `UniformDigits.Tape.Budget, `UniformDigits.Tape.output, `UniformDigits.BinaryCompute.banks,
    `UniformDigits.BinaryCompute.rawTerms, `UniformDigits.BinaryCompute.rawZero,
    `UniformDigits.BinaryCompute.family, `UniformDigits.BinaryCompute.position,
    `UniformDigits.BinaryCompute.zeroLocal, `UniformDigits.BinaryCompute.assignment,
    `UniformDigits.BinaryCompute.program, `UniformDigits.BinaryCompute.enumerate,
    `UniformDigits.BinaryCompute.Family, `UniformDigits.BinaryCompute.Position,
    `UniformDigits.BinaryCompute.Local, `UniformDigits.BinaryCompute.Assignments,
    `UniformDigits.word, `UniformDigits.digit, `UniformDigits.recover,
    `Disk.Binary.firstExponent, `Disk.Binary.trial, `Disk.Binary.requestedExponent,
    `Disk.Binary.requestedX, `Disk.Binary.requestedAnswers, `Disk.Binary.report,
    `RampBand.spacing, `RampBand.test, `RampBand.scan, `RampBand.stripQ,
    `Disk.Binary.Sensor.movingQ, `Disk.Binary.Sensor.spaceQ]
  let mut union : NameSet := {}
  let mut used : NameSet := {}
  -- Isolate the length. The other program roots also use the input
  -- fields, so their calls cannot certify this particular computation.
  let formula := [``OnePeriod.block]
  -- Check each phase separately. The search on J,t cannot see shifts or gaps.
  let search := [``RampWindow.Wide.spacing]
  let trial := [``RampWindow.Wide.test]
  let cellLoop := [``RampWindow.Wide.scan]
  let cellOps := [``RampWindow.Wide.row, ``RampWindow.Wide.checkCell,
    ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.block]
  let bounds := [``RampWindow.Wide.M, ``RampWindow.Wide.offset,
    ``RampWindow.Wide.unit, ``RampWindow.Wide.depth]
  let marksAt := [``marks, ``passAt, ``rationalPrimes, ``endpoint]
  let exact := [``cutMarks, ``gaps, ``failed, ``failedRatio]
  let scales := [``checkScale, ``checkLong, ``checkShift, ``shifts]
  let translated := [``Intervals.gridPair, ``Intervals.gridTable]
  let gapList := [``RampWindow.Wide.gapTable]
  let shifted := marksAt ++ exact ++ scales ++ witness ++ translated ++ gapList
  let certificate := [``checkScale]
  let fullLoop := [``checkLong]
  for group in [witness,formula,cellLoop,trial,search,wide,gapList,fullLoop,certificate,roots] do
    let mut seen : NameSet := {}
    let mut todo : Array (Name × Name) := #[]
    for root in group do
      if seen.contains root then throwError "repeated root {root}"
      let some d := IR.findEnvDecl env root | throwError "no IR for {root}"
      let inputs := d.params.map (·.ty)
      let data := (inputs.filter (· != .erased)).size
      if common.contains root && data != 1 then
        throwError "unexpected argument list for {root}: {repr inputs}"
      if [``explicitPower, ``explicitX].contains root && data != 2 then
        throwError "unexpected argument list for {root}: {repr inputs}"
      if root == ``explicitAnswers && data != 3 then
        throwError "unexpected argument list for {root}: {repr inputs}"
      if assignments.contains root && data != 2 then
        throwError "unexpected assignment arguments for {root}: {repr inputs}"
      if (sums ++ split ++ [``Whole.digitTotal,``Whole.adjustment]).contains root && data != 4 then
        throwError "unexpected lane arguments for {root}: {repr inputs}"
      if (raw ++ localShares).contains root && data != 5 then
        throwError "unexpected position arguments for {root}: {repr inputs}"
      if root == ``Weight.Program.finish && data != 6 then
        throwError "unexpected pair inputs for {root}: {repr inputs}"
      if root == ``Weight.Program.digit && data != 4 || root == ``Weight.Program.correction && data != 3 then
        throwError "unexpected lane inputs for {root}: {repr inputs}"
      if root == ``Weight.triple && data != 3 || root == ``Weight.Table.Triple.onSlot && data != 4 then
        throwError "unexpected three-piece arguments for {root}: {repr inputs}"
      if root == ``Weight.Table.Triple.enumerate && data != 5 then
        throwError "unexpected site arguments for {root}: {repr inputs}"
      if [``SignalCheck.leftQ, ``SignalCheck.rightQ, ``SignalCheck.outputQ, ``SignalCheck.chooseQ].contains root &&
          data != 2 then throwError "unexpected binary input count for {root}"
      if root == ``SignalCheck.tentQ && data != 7 then throwError "unexpected row arguments for {root}"
      if component.contains root && data != 5 then
        throwError "unexpected sector arguments for {root}: {repr inputs}"
      if root == ``BinaryCompute.Seed.signal && data != 4 then
        throwError "unexpected auxiliary sum arguments for {root}: {repr inputs}"
      if [``RampWindow.Wide.spacing, ``RampWindow.Wide.offset, ``RampWindow.Wide.M,
          ``RampWindow.Wide.depth, ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.block].contains root &&
          (inputs.size != 2 || data != 2) then
        throwError "unexpected search or grid parameter arguments for {root}: {repr inputs}"
      if [``RampWindow.Wide.test, ``RampWindow.Wide.left, ``RampWindow.Wide.right,
          ``RampWindow.Wide.unit, ``RampWindow.Wide.checkCell, ``RampWindow.Wide.row].contains root &&
          (inputs.size != 3 || data != 3) then
        throwError "unexpected interval arguments for {root}: {repr inputs}"
      if root == ``RampWindow.Wide.scan && (inputs.size != 4 || data != 4) then
        throwError "unexpected grid arguments for {root}: {repr inputs}"
      if root == ``gaps && (inputs.size != 1 || data != 1) then
        throwError "unexpected gap arguments for {root}: {repr inputs}"
      if [``cutMarks, ``failed, ``failedRatio, ``RampWindow.Wide.gapTable].contains root &&
          (inputs.size != 3 || data != 3) then
        throwError "unexpected exact scan or table arguments for {root}: {repr inputs}"
      if root == ``endpoint && (inputs.size != 5 || data != 5) then
        throwError "unexpected endpoint arguments for {root}: {repr inputs}"
      if [``checkScale, ``checkLong, ``belowPow].contains root && (inputs.size != 2 || data != 2) then
        throwError "unexpected scale arguments for {root}: {repr inputs}"
      if [``checkShift, ``marks, ``probePoints].contains root && (inputs.size != 3 || data != 3) then
        throwError "unexpected scan arguments for {root}: {repr inputs}"
      if [``shifts, ``passAt, ``rationalPrimes].contains root && (inputs.size != 4 || data != 4) then
        throwError "unexpected prime test arguments for {root}: {repr inputs}"
      if root == ``firstWitness && (inputs.size != 5 || data != 5) then
        throwError "unexpected witness arguments for {root}: {repr inputs}"
      todo := todo.push (root,root)
      seen := seen.insert root
    let mut next := 0
    while next < todo.size do
      let (n,root) := todo[next]!
      next := next + 1
      union := union.insert n
      if (`Classical).isPrefixOf n || (`Real).isPrefixOf n then
        throwError "non-numerical call in {root}: {n}"
      if retired.any (·.isPrefixOf n) then
        throwError "retired program called from {root}: {n}"
      if [cellLoop,trial,search,wide].contains group && shifted.any (·.isPrefixOf n) then
        throwError "the common search has a shift-dependent call in {root}: {n}"
      if group == cellLoop && (trial ++ search ++ bounds).any (·.isPrefixOf n) then
        throwError "a single cell scan calls the parameter search: {n}"
      if group == trial && search.any (·.isPrefixOf n) then
        throwError "the fixed-H test restarts its own search: {n}"
      if group == gapList && (scales ++ witness ++ wide ++ translated).any (·.isPrefixOf n) then
        throwError "normalizing the failed gaps calls a cell scan, spacing or witness program: {n}"
      if group == formula && !arithmetic.contains n then
        throwError "unexpected operation in the length formula: {n}"
      if group == fullLoop && (``checkScale).isPrefixOf n then
        throwError "enumeration calls the scale test in {root}: {n}"
      if (group == fullLoop || group == certificate) && (witness ++ wide ++ gapList ++ translated).any (·.isPrefixOf n) then
        throwError "certificate calls a witness or spacing function in {root}: {n}"
      if witness.contains root && (scales ++ exact ++ wide ++ gapList ++ translated).any (·.isPrefixOf n) then
        throwError "witness calls a global scan, table or spacing program in {root}: {n}"
      let some d := IR.findEnvDecl env n | throwError "no IR in {root}: {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid IR dependency in {root}: {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external in {root}: {n}"
        used := used.insert n
      | _ => _root_.Pure.pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push (dep,root)
    let shared := marksAt ++ [``period, ``growth]
    let gapsUsed := shared ++ [``cutMarks, ``gaps, ``failed]
    let required :=
      if group == cellLoop then cellOps
      else if group == trial then bounds ++ cellLoop ++ cellOps
      else if group == search then trial ++ bounds ++ cellLoop ++ cellOps
      else if group == gapList then gapsUsed
      else if group == certificate then fullLoop
      else if group == fullLoop then gapsUsed ++ [``failedRatio, ``belowPow,
        ``checkShift, ``shifts]
      else if group == witness then shared ++ [``probePoints, ``firstTrue, ``firstWitness]
      else []
    for dep in required do
      unless seen.contains dep do throwError "missing call to {dep} from {group}"
    if group == formula then
      for dep in arithmetic do
        unless seen.contains dep do throwError "explicit length omits {dep}"
      logInfo m!"OnePeriod.block reaches exactly {seen.size} IR declarations"
    else
      unless group.isEmpty do logInfo m!"{group.length} roots reach {seen.size} IR declarations"
  logInfo m!"{witness.length + roots.length} roots reach {union.size} distinct IR declarations including {used.size} listed externals"

end Disk.Binary.Runtime
