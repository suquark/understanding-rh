import RH.Digits.Holdings.BinaryInitialHold
import RH.Digits.Holdings.BinaryChoiceLocal
import RH.Digits.Fans.BinaryComputeSeed
import RH.Digits.Fans.BinaryConvexSites
import RH.Digits.Fans.BinaryChoiceGrid

/-!
First split the permuted word, then split the sum of the original
word and the inverse permutation of the chosen upper packets.
Each fan has one independent list of positive-index packets. The
mask fan retains its common left endpoint at every rank.
-/

namespace UniformDigits.BinaryView
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open BinaryCompute
open scoped Classical
noncomputable section

variable (v : Params) (n : ℕ)

def origin : View Plane (Core n) :=
  BinaryInitial.start n (BinaryCompute.controllerHeight v)

/-- The origin belongs to the hull even with no extra sites. -/
def given (_v : Params) : Finset Plane := ∅

theorem core_hold : (origin v n).center.HoldsOn (Cell.hull (given v)) id :=
  BinaryChoice.at_origin id

/-- The first packet is the remaining sum once all later packets are fixed. -/
def appendFan {I : Type} (V : View Plane I) (x : I → Word n) :
    View Plane (I × Front v n) :=
  V.comap Prod.fst ⊔ View.join fun i : Rank v =>
    View.copies (BinaryChoice.points v (given v) i)
      (fun z => fun l => leaves (x z.1 l) (z.2 l) i)

/-- At the origin the full assignment includes the new free packets.
In particular one can compute the second word there. -/
theorem retain {I : Type} {V : View Plane I} (x : I → Word n)
    (_h : V.center.HoldsOn (Cell.hull (given v)) id) :
    (appendFan v n V x).center.HoldsOn (Cell.hull (given v)) id :=
  BinaryChoice.at_origin id

abbrev Before := Core n × Fronts v n

def ordered : Before v n ≃ ((Core n × Front v n) × Front v n) where
  toFun z := ((z.1,z.2 false),z.2 true)
  invFun z := (z.1.1,fun b => if b then z.2 else z.1.2)
  left_inv z := Prod.ext rfl (funext fun b => by cases b <;> rfl)
  right_inv _ := rfl

def splitBoth : View Plane (Before v n) :=
  (appendFan v n (appendFan v n (origin v n) BinaryCompute.first)
    (second v n)).comap (ordered v n)

/-- The unselected ranks of each of the two word fans. -/
abbrev Missing := Bool × {i : Rank v // omitted v i}

def missingWord (j : Missing v) (z : Before v n) (l : Fin n) : ZMod 2 :=
  leaves (if j.1 then second v n (z.1,z.2 false) l else first z.1 l)
    (z.2 j.1 l) j.2.val

theorem missing_held (j : Missing v) :
    (splitBoth v n).center.HoldsOn (BinaryChoice.cell v (given v) j.2.val)
      (missingWord v n j) := by
  apply BinaryChoice.copied
  rcases j with ⟨b,i⟩
  cases b
  · exact fun _ _ _ h => h.1.2 i.val
  · exact fun _ _ _ h => h.2 i.val

/-- The extra copies read the same choices on the same assignments. -/
def before : View Plane (Before v n) :=
  splitBoth v n ⊔ View.join (fun j => View.copy axis (missingWord v n j))

def fan (b : Bool) : View Plane (Seed v n) :=
  View.join fun i : Rank v =>
    View.copies (BinaryChoice.points v (given v) i)
      (fun z : Seed v n => fun l => z.packet b l i)

/-- Both comparisons retain every mask at the negative site.
The enlarged comparison also records their sum at the positive site. -/
def leftSite : Plane := (32*(v.m:ℝ) - (v.m:ℝ)^10) • axis
def rightSite : Plane := (32*(v.m:ℝ) + (v.m:ℝ)^10) • axis

def labels : View Plane (Seed v n) :=
  View.join fun i : Rank v =>
    View.copies (BinaryChoice.points v {leftSite v} i) (fun z : Seed v n => z.mask i)

def seed : View Plane (Seed v n) :=
  (before v n).comap Prod.fst ⊔ labels v n

theorem origin_le :
    (origin v n).comap (fun z : Seed v n => z.core) ≤ seed v n :=
  fun _ _ _ h => h.1.1.1.1

theorem fan_le (b : Bool) : fan v n b ≤ seed v n := by
  cases b
  · exact fun _ _ _ h => h.1.1.1.2
  · exact fun _ _ _ h => h.1.1.2

theorem label_le (i : Rank v) :
    View.copies (BinaryChoice.points v ∅ i) (fun z : Seed v n => z.mask i) ≤ seed v n :=
  by
    intro p x y h t
    apply h.2 i
    simp only [BinaryChoice.points,BinaryInitial.path,Finset.mem_union,
      Finset.notMem_empty,false_or] at t ⊢
    tauto

theorem mask_left (i : Rank v) :
    (seed v n).center.Holds (leftSite v) (fun z : Seed v n => z.mask i) :=
  .actual fun _ _ h => h.1.2 i (BinaryChoice.old_sites v _ i (Finset.mem_singleton_self _))

theorem packet (b : Bool) (i : Rank v) (l : Fin n) :
    (seed v n).center.HoldsOn (BinaryChoice.cell v (given v) i)
      (fun z : Seed v n => z.packet b l i) := by
  have h : View.copies (BinaryChoice.points v (given v) i)
      (fun z : Seed v n => fun l => z.packet b l i) ≤ seed v n :=
    fun _ _ _ e => fan_le v n b e i
  exact (BinaryChoice.copied h).map fun x => x l

theorem omitted_packet (b : Bool) (i : Rank v) (l : Fin n) (h : omitted v i) :
    (seed v n).center.HoldsOn (Cell.seg axis) (fun z : Seed v n => z.packet b l i) := by
  rw [← Cell.hull_singleton]
  apply BinaryChoice.copied
  rw [View.copies_singleton]
  intro p s t e atAxis
  exact congrFun (e.1.2 (b,⟨i,h⟩) atAxis) l

theorem mask (i : Rank v) :
    (seed v n).center.HoldsOn (BinaryChoice.cell v ∅ i)
      (fun z : Seed v n => z.mask i) :=
  BinaryChoice.copied (label_le v n i)

end
end UniformDigits.BinaryView
