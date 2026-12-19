module
public import RH.Supplement.PrimeOrder.OrderedPlan
public import RH.Supplement.Tables.MeshReady
public import RH.Prices.Places.Slopes.OffsetPool

/-! The list of rational sectors and their comparisons is generated
once for the whole book, even when a block has several real uses. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Activation DigitLabels NumberField High.History
namespace ExactPrice.Offset
open Payments Temperatures

structure PageOrder (L : Type) where
  data : Data L
  pages : List (FiniteSlopes.Sheet L)
  pool : Finset Nat.Primes
  level : ℕ

namespace PageOrder

variable {L : Type}

def read {n : ℕ} (D : Data L) (base : FiniteSlopes.Sheet L) (A : ℕ)
    (y : Fin n → L → ℤ) (book : High.History.Book) (b N k : ℕ) : PageOrder L :=
  ⟨D, Serial.all base A y book N, SlopeStep.pool book b, k⟩

variable (u : PageOrder L)

/-- The level bounds every requested inverse scale. The sites
of a moved tensor need not lie in the box used to calibrate edges. -/
def jobs := u.pages.flatMap fun a => Pullback.Batch.requested (a.raw u.data) u.pool u.level u.level

/-- Print the common edge tests once, independently of the number of pages. -/
def ground : GroundInput :=
  if u.pages.isEmpty then ⟨[],[]⟩ else Pullback.Batch.schedule u.jobs u.level

def contains {S : Sensors (𝓞 ℚ) L} (a : Roster S) : Prop :=
  ∃ h : S.I → Height, FiniteSlopes.project a h ∈ u.pages

variable {S : Sensors (𝓞 ℚ) L} (a : Roster S) (mem : u.contains a)

include mem in
theorem listed : Pullback.Batch.requested (a.raw u.data) u.pool u.level u.level ⊆ u.jobs := by
  intro j hj
  apply List.mem_flatMap.mpr
  obtain ⟨height,hh⟩ := mem
  refine ⟨_,hh,?_⟩
  exact hj

include mem in
theorem covered {r} (h : Meets u.ground r) :
    Meets (Pullback.Batch.schedule
      (Pullback.Batch.requested (a.raw u.data) u.pool u.level u.level) u.level) r := by
  have hp : u.pages.isEmpty = false := by
    obtain ⟨height,hh⟩ := mem
    cases e : u.pages with
    | nil => simp [e] at hh
    | cons => rfl
  simp only [ground,hp,Bool.false_eq_true,ite_false] at h
  refine ⟨h.geometry,fun p h' => h.arithmetic p ?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
  exact List.mem_map_of_mem (listed u a mem hj)

end PageOrder
end ExactPrice.Offset
end
