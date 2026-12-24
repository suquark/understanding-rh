import Supplement.Sector.TicketWinner

/- Retain the two degree vectors when scanning. Forgetting them gives
   the original list in its original order. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.RationalOnly ExactPrice.Issue

namespace TicketLower

structure WithTotals (I : Type) where
  powers : I → ℕ
  degrees : I → ℕ
  N : ℕ
  array : RawCode
  score : Amount

variable {I : Type}

def WithTotals.entry (r : WithTotals I) : Entry := (r.N,r.array,r.score)

def pick (n : ℕ) (T : RawCode) (B : Amount) (q : GroundInput)
    (sol : List Amount) (l : List (WithTotals I)) : Option (WithTotals I) :=
  l.find? fun r => (winner n T B q sol [r.entry]).isSome

theorem pick_entry (n : ℕ) (T : RawCode) (B : Amount) (q : GroundInput)
    (sol : List Amount) (l : List (WithTotals I)) :
    (pick n T B q sol l).map WithTotals.entry =
      winner n T B q sol (l.map WithTotals.entry) := by
  unfold pick winner
  rw [List.find?_map]
  congr 2
  funext r
  simp [List.find?_cons]
  split <;> rename_i h <;> exact h.symm

variable [DecidableEq I] (ps rs : List I)
    (encode : ℕ → (I → ℕ) → (I → ℕ) → RawCode × Amount)

def namedScan (m : ℕ) : List (WithTotals I) :=
  (List.range m).flatMap fun k => (vectors m ps).flatMap fun a =>
    (vectors m rs).filterMap fun d =>
      (keep (encode (k+1) a d)).map fun sz => ⟨a,d,k+1,sz.1,sz.2⟩

theorem namedScan_eq (m : ℕ) :
    (namedScan ps rs encode m).map WithTotals.entry =
      scan ps rs (fun N a d => keep (encode N a d)) m := by
  simp only [namedScan,scan,List.map_flatMap,List.map_filterMap,
    Function.comp_def,Option.map_map,WithTotals.entry]

theorem namedScan_valid
    {m : ℕ} {r : WithTotals I} (h : r ∈ namedScan ps rs encode m) :
    0 < r.N ∧ r.N ≤ m ∧ (∀ i, r.powers i ≤ m) ∧ (∀ i, r.degrees i ≤ m) ∧
    encode r.N r.powers r.degrees = (r.array,r.score) ∧ hasOdd r.array = true := by
  simp only [namedScan,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    Option.map_eq_some_iff] at h
  obtain ⟨k,hk,a,ha,d,hd,s,hs,rfl⟩ := h
  refine ⟨Nat.succ_pos _,hk,((vectors_ok m ps a).mp ha).1,((vectors_ok m rs d).mp hd).1,?_⟩
  unfold keep at hs
  split at hs
  · rename_i h
    cases Option.some.inj hs
    exact ⟨rfl,h⟩
  · contradiction

def Picked (n : ℕ) (T : RawCode) (B : Amount) (q : GroundInput) (sol : List Amount)
    (ps rs : List I) (encode : ℕ → (I → ℕ) → (I → ℕ) → RawCode × Amount) (m : ℕ) : Prop :=
  let x := Certificate.answer q sol
  ∃ r ∈ namedScan ps rs encode m,
    pick n T B q sol (namedScan ps rs encode m) = some r ∧
    winner n T B q sol (scan ps rs (fun N a d => keep (encode N a d)) m) = some r.entry ∧
    0 < r.N ∧ r.N ≤ m ∧ (∀ i, r.powers i ≤ m) ∧ (∀ i, r.degrees i ≤ m) ∧
    encode r.N r.powers r.degrees = (r.array,r.score) ∧ hasOdd r.array = true ∧
    (x (global T)).val + B.val + 16*n*Real.log 2 <
        ((x (global r.array)).val + r.score.val) / (r.N:ℝ) ∧
    (x (global T)).val + B.val + 10*n <
        ((x (global r.array)).val + r.score.val) / (r.N:ℝ)

variable {n : ℕ} {T : RawCode} {B : Amount}

theorem scan_winner (ok : ∀ᶠ k in atTop,
    checkAt n T B (scan ps rs (fun N a d => keep (encode N a d))) k = true) :
    let out := report n T B (scan ps rs (fun N a d => keep (encode N a d))) ok
    Picked n T B (prefixAt out.1) out.2.2.1 ps rs encode out.1 := by
  let out := report n T B (scan ps rs (fun N a d => keep (encode N a d))) ok
  let q := prefixAt out.1
  let sol := out.2.2.1
  let l := namedScan ps rs encode out.1
  obtain ⟨_,_,_,u,_,hit,hi16,lo10⟩ := report_winner ok
  have eq : (pick n T B q sol l).map WithTotals.entry = some u := by
    rw [pick_entry,namedScan_eq]
    exact hit
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp eq
  have m : r ∈ l := List.mem_of_find?_eq_some hr
  obtain ⟨hp,hle,ha,hd,enc,odd⟩ := namedScan_valid ps rs encode m
  refine ⟨r,m,hr,hit,hp,hle,ha,hd,enc,odd,?_,?_⟩
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
    exact hi16
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr hp),mul_comm]
    exact lo10

end TicketLower
