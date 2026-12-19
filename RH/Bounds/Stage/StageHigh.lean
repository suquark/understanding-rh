module
public import RH.Bounds.Stage.StageLow
public import RH.Bounds.PrimePowers.High.NumericHistory
import all RH.Bounds.PrimePowers.High.Tents
import all RH.Bounds.PrimePowers.Low.Near

/-! The logarithms in the mathematical description of a high block
encode positive roots. Read the exponent and radicand directly. -/
public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation High High.History
open NumberField Primes
namespace ExactPrice.Temperatures
open Offset

@[expose] def high (A k : ℕ) (y : ℚ) : Height :=
  ⟨k,(32*(A:ℚ))^k*y⟩

/-- One stage and the ordered roots that enter together. -/
structure BlockData where
  stage : Stage
  roots : Roots

@[expose] def laterBlocks (r : Roots) (s : Stage) : List BlockData :=
  r.values.map fun y => ⟨s,⟨r.k,[y]⟩⟩

@[expose] def blocks (b : Book) : List BlockData :=
  laterBlocks b.last .third ++ (laterBlocks b.middle .second ++ [⟨.first,b.initial⟩])

noncomputable def BlockData.batch (a : BlockData) := a.roots.block a.stage

theorem blocks_hist (b : Book) : (blocks b).map BlockData.batch = b.hist := by
  simp [blocks,BlockData.batch,Book.hist,laterBlocks,Roots.later,Roots.block,Function.comp_def]

theorem blocks_positive (b : Book) (good : b.good) : ∀ a ∈ blocks b, a.roots.positive := by
  have h (r : Roots) (s : Stage) (hr : r.positive) : ∀ a ∈ laterBlocks r s, a.roots.positive := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact ⟨hr.1, by simpa using hr.2 y hy⟩
  intro a ha
  rcases List.mem_append.mp ha with first | more
  · exact h _ _ good.2.2 a first
  rcases List.mem_append.mp more with second | last
  · exact h _ _ good.2.1 a second
  obtain rfl := List.mem_singleton.mp last
  exact good.1

@[expose] def BlockData.heights (a : BlockData) (A : ℕ) : List Height :=
  let power := (32*(A:ℚ))^a.roots.k
  a.roots.values.map fun y => ⟨a.roots.k,power*y⟩

theorem BlockData.length_heights (a : BlockData) (A : ℕ) :
    (a.heights A).length = a.roots.values.length := by
  simp [heights]

@[expose] def BlockData.value (a : BlockData) (A : ℕ) {m : ℕ}
    (e : m = a.roots.values.length) (j : Fin m) :=
  (a.heights A).get (j.cast (e.trans (a.length_heights A).symm))

variable {P : ScaleParams} {A : ℕ} (ha : 0 < A) (hc : P.c = 1 / (2*A))

include ha hc in
theorem high_ok {k : ℕ} (hk : 0 < k) {y : ℚ} (hy : 0 < y) (s : Stage) :
    (high A k y).Matches (shape (radius P) ⟨s,center k y⟩) := by
  unfold shape
  refine ⟨Straight.near _ _ _,hk,?_⟩
  change (4 / (radius P).outer * Real.exp (center k y))^k = (↑((32 * (A:ℚ))^k*y):ℝ)
  rw [mul_pow,center_pow hk hy,Rat.cast_mul,Rat.cast_pow,Slopes.highStep_cast P ha hc]

end ExactPrice.Temperatures
end
