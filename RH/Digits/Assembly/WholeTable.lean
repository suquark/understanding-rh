import RH.Digits.Assembly.WholeWidthsPair
import RH.Bounds.PrimePowers.Readout.DenseSite
import RH.Digits.Tables.WeightViewRaw

/-! At each position keep the two complementary vectors with that
position's raw data. The ordinary table adds a single signed quotient.
The enlarged table also records the pads and the output. -/
namespace UniformDigits.Whole
open BinaryCompute
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section
variable (v : Params) (n : ℕ)

def lifted (i : Index v) (T : View Plane (Weight.Table.Raw (atPosition v i) n)) :
    View Plane (Block v n i) :=
  twoCopies T (xMinus (splitHeight v)) (xPlus (splitHeight v)) (zLabel v n i)

def atBase (i : Index v) := lifted v n i (Weight.Table.rawView (atPosition v i) n)
def atFull (i : Index v) := lifted v n i (Weight.Table.rawMore (atPosition v i) n)

def stage : View Plane (Assign v n) := View.pi (atFull v n)

def table : View Plane (Assign v n) :=
  View.pi (atBase v n) ⊔ View.copy axis (fun i l => k v n l i)

def full : View Plane (Assign v n) :=
  stage v n ⊔ View.copy axis (fun i l => k v n l i) ⊔ View.copy outputSite (fun i l => y v n l i)

theorem stage_le : stage v n ≤ full v n :=
  le_sup_left.trans le_sup_left

theorem raw_le (j : Index v) :
    (Weight.Table.rawView (atPosition v j) n).comap (proj v n j) ≤ table v n :=
  fun _ _ _ h => (h.1 j).1

theorem stage_more (j : Index v) :
    (Weight.Table.rawMore (atPosition v j) n).comap (proj v n j) ≤ stage v n :=
  fun _ _ _ h => (h j).1

theorem more_le (j : Index v) :
    (Weight.Table.rawMore (atPosition v j) n).comap (proj v n j) ≤ full v n :=
  (stage_more v n j).trans (stage_le v n)

theorem table_le_full : table v n ≤ full v n :=
  fun _ _ _ h => ⟨fun j => ⟨⟨(h.1.1 j).1.1.1,(h.1.1 j).1.2⟩,(h.1.1 j).2⟩, h.1.2⟩

theorem atPlus (i : Index v) :
    (atFull v n i).center.Holds (xPlus (splitHeight v)) (rightLabel v n i) :=
  .actual fun _ _ h => h.1.2.2 rfl

theorem stage_minus (j : Index v) (l : Fin n) :
    (stage v n).center.Holds (xMinus (splitHeight v)) (fun e => uMinus v n j l (e j)) :=
  .actual fun _ _ h => congrArg (fun a : ZMod (2^v.N) => (a.val:ℤ))
    (congrFun ((h.1 j).2.1 rfl) l)

theorem stage_plus (j : Index v) (l : Fin n) :
    (stage v n).center.Holds (xPlus (splitHeight v)) (fun e => uPlus v n j l (e j)) :=
  .actual fun _ _ h => congrArg (fun a : ZMod (2^v.N) => (a.val:ℤ))
    (congrFun ((h.1 j).2.2 rfl) l)

theorem hold_U (l : Fin n) :
    (table v n).center.Holds (xMinus (splitHeight v)) (U v n l) := by
  refine .actual fun a b h => ?_
  unfold U
  have he : ∀ j, uMinus v n j l (a j) = uMinus v n j l (b j) := fun j =>
    congrArg (fun z : ZMod (2^v.N) => (z.val:ℤ)) (congrFun ((h.1.1 j).2.1 rfl) l)
  simp_rw [he]

theorem hold_V (l : Fin n) :
    (table v n).center.Holds (xPlus (splitHeight v)) (V v n l) := by
  refine .actual fun a b h => ?_
  unfold V
  have he : ∀ j, uPlus v n j l (a j) = uPlus v n j l (b j) := fun j =>
    congrArg (fun z : ZMod (2^v.N) => (z.val:ℤ)) (congrFun ((h.1.1 j).2.2 rfl) l)
  simp_rw [he]

theorem hold_k (l : Fin n) : (table v n).center.Holds axis (k v n l) :=
  .actual fun _ _ h => congrFun (h.1.2 rfl) l

theorem hold_y (l : Fin n) : (full v n).center.Holds outputSite (y v n l) :=
  .actual fun _ _ h => congrFun (h.1.2 rfl) l

theorem full_U (l : Fin n) :
    (full v n).center.Holds (xMinus (splitHeight v)) (U v n l) :=
  (hold_U v n l).mono (View.center_mono (table_le_full v n))

end
end UniformDigits.Whole
