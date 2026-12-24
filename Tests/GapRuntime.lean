import RH.Primes.Search.WideBand
import RH.Primes.Search.WideStop
import RH.Primes.Tests.BinaryEndInteger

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

namespace RampWindow.Wide.Runtime

/-- The least test success, without upgrading sufficiency to necessity
    for the analytic inequality at arbitrary real endpoints. -/
theorem spacing_iff (J t H : ℕ) :
    spacing J t = H ↔ 20*J*t ≤ H ∧ test J t H = true ∧
      ∀ h, 20*J*t ≤ h → h < H → test J t h = false := by
  obtain ⟨start,_,least⟩ := spacing_spec J t
  have good : test J t (spacing J t) = true := Nat.find_spec (succeeds J t)
  constructor
  · rintro rfl
    refine ⟨start,good,fun h hs lt => Bool.eq_false_iff.mpr ?_⟩
    exact fun ok => lt.not_ge (least h hs ok)
  · rintro ⟨h,yes,prev⟩
    exact le_antisymm (least H h yes) (le_of_not_gt fun lt =>
      Bool.noConfusion (good.symm.trans (prev _ start lt)))

theorem half_open_block (u v : ℝ) :
    between u v = block ⌊u⌋₊ ⌊v⌋₊ := by
  ext p
  rw [mem_between,mem_block,Nat.floor_lt' p.prop.ne_zero,Nat.le_floor_iff' p.prop.ne_zero]

#print axioms spacing_iff
#print axioms half_open_block
#print axioms RampWindow.Wide.checkCell_iff
#print axioms RampWindow.Wide.test_iff
#print axioms RampWindow.Wide.sound
#print axioms RampWindow.Wide.spacing_spec

end RampWindow.Wide.Runtime
