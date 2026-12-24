module
public import RH.Bounds.Cold.PairedTables
public import RH.Digits.Line.Straight
import Mathlib.Tactic.Abel
public import RH.Digits.Labels.Cell
public import RH.Bounds.PrimePowers.Readout.Join
import all RH.Bounds.Cold.PairedTables

/-!
Zero-cost copies under later substitution of the assignment set.
Matching residues at the two segment endpoints can be read with
a single line. The labels of a sequence of splits are then recovered
in the order of the cuts.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical RealInnerProductSpace
open PriceDescent.Window Finset Cell

namespace UniformDigits.BinaryRead

variable {Ω : Type*} {μ : Filter Ω} {I E G X Y : Type}
  {q : ℕ} [Fact q.Prime] {J : Ice μ (ZMod q)}
  {V : View Plane I} {U D A B : Cell}

/-- The later records W can contain additional assignments and copies.
For every positive integer b the charge is eventually at most 1/b. -/
def Available (J : Ice μ (ZMod q)) (V : View Plane I) (U : Cell) (x : I → G) : Prop :=
  ∀ (E : Type) [Finite E] [Nonempty E] (c : E → I) (W : View Plane E),
    V.comap c ≤ W.center → ∀ b : ℕ, 0 < b → ∀ᶠ u in μ,
      J.center (W ⊔ View.copies U.vertices (x ∘ c)) u ≤ J.center W u + 1/(b : ℝ)

namespace Available

variable {x : I → G} {y : I → X}

private theorem free [Finite E] [Nonempty E] (h : Available J V U x)
    (c : E → I) (W : View Plane E) (hw : V.comap c ≤ W.center) :
    Free J W (View.copies U.vertices (x ∘ c)) :=
  fun T ht => h E c T (hw.trans (View.center_mono ht))

theorem of_holds (J : Ice μ (ZMod q)) (h : V.center.HoldsOn U x) :
    Available J V U x := by
  intro E _ _ c W hw
  exact copied ((h.pull_center hw).subset U.vertices_subset) W le_rfl

theorem at_site (J : Ice μ (ZMod q)) {p : Plane} (h : V.center.Holds p x) :
    Available J V (Cell.seg p) x :=
  of_holds J (View.holdsOn_hull_iff.mpr (by simpa [View.HoldsOn] using h))

theorem merge (hx : Available J V U x) (hy : Available J V D x) :
    Available J V (U ⊔ D) x := by
  intro E _ _ c W hw
  have h := (hx.free c W hw).sup (hy.free c W hw)
  refine h.step (copied ?_) le_sup_right W le_rfl
  apply View.HoldsOn.subset _ (Cell.vertices_subset _)
  exact View.holdsOn_sup_iff.mpr ⟨held (le_sup_left.trans le_sup_right),
      held (le_sup_right.trans le_sup_right)⟩

theorem compute (hx : Available J V U x) (hy : Available J V U y) (op : G → X → Y) :
    Available J V U (fun i => op (x i) (y i)) := by
  intro E _ _ c W hw
  have h := (hx.free c W hw).sup (hy.free c W hw)
  refine h.step (B := View.copies U.vertices ((fun i => op (x i) (y i)) ∘ c))
    (copied ?_) le_sup_right W le_rfl
  intro z hz
  exact ((View.has_copies hz (x ∘ c)).holds.mono
    ((le_sup_left.trans le_sup_right).trans le_sup_left)).map₂
    ((View.has_copies hz (y ∘ c)).holds.mono
    ((le_sup_right.trans le_sup_right).trans le_sup_left)) op

theorem map (hx : Available J V U x) (f : G → X) : Available J V U (f ∘ x) :=
  hx.compute hx (fun a _ => f a)

theorem congr {z : I → G} (hx : Available J V U x) (h : ∀ i, x i = z i) :
    Available J V U z := (funext h : x = z) ▸ hx

theorem shrink (hx : Available J V U x) (h : ∀ P, D.support P ≤ U.support P) :
    Available J V D x := by
  intro E _ _ c W hw
  refine (hx.free c W hw).step (B := View.copies D.vertices (x ∘ c))
    (covered (U := U) (held le_sup_right) ?_) le_sup_right W le_rfl
  rw [Cell.hull_vertices]
  exact h

theorem pull (hx : Available J V U x) (a : E → I) {W : View Plane E}
    (h : V.comap a ≤ W.center) : Available J W U (x ∘ a) := by
  intro F _ _ c T ht
  have hc : (W.comap c).center ≤ T.center :=
    (View.center_mono ht).trans_eq (View.center_center _)
  exact hx F (a ∘ c) T ((View.comap_mono h c).trans ((W.comap_center_le c).trans hc))

/-- Forget the temporary vertices after copying a label to the points
in s. This form also covers a single copy at the horizontal endpoint. -/
theorem copies [Finite I] [Nonempty I] (hx : Available J V U x)
    {s : Finset Plane} (h : ∀ P, (Cell.hull s).support P ≤ U.support P) (b : ℕ) (hb : 0 < b) :
    ∀ᶠ u in μ, J.center (V ⊔ View.copies s x) u ≤ J.center V u + 1/(b : ℝ) := by
  refine (hx.free id V V.le_center).step (B := View.copies s x)
    (covered (U := U) (held le_sup_right) h) le_sup_right V le_rfl b hb

section Group
variable [AddCommGroup G] [Finite G] {x y z w : I → G}

theorem both_sides {a b : Plane} (hx : Available J V U x) (hy : Available J V (Cell.seg a) y)
    (hz : Available J V A z) (hw : Available J V (Cell.seg b) w) (eq : x+y = z+w)
    (cover : ∀ P, max ((Cell.seg a).support P) ((Cell.seg b).support P) ≤ max (min (U.support P) ((Cell.seg a).support P))
      (min (A.support P) ((Cell.seg b).support P))) :
    Available J V (Cell.seg a ⊔ Cell.seg b) (x+y) := by
  intro E _ _ c W hc
  have h := ((hx.free c W hc).sup (hy.free c W hc)).sup
    ((hz.free c W hc).sup (hw.free c W hc))
  refine h.step (B := View.copies (Cell.seg a ⊔ Cell.seg b : Cell).vertices ((x+y) ∘ c)) ?_ le_sup_right W le_rfl
  have su (c : E → I) : (x ∘ c)+(y ∘ c) = (z ∘ c)+(w ∘ c) :=
    congrArg (· ∘ c) eq
  exact Straight.segment_sum (held ((le_sup_left.trans le_sup_left).trans le_sup_right))
    (held (U:=Cell.seg a) ((le_sup_right.trans le_sup_left).trans le_sup_right) a (Cell.seg_le.mp le_rfl))
    (held ((le_sup_left.trans le_sup_right).trans le_sup_right))
    (held (U:=Cell.seg b) ((le_sup_right.trans le_sup_right).trans le_sup_right) b (Cell.seg_le.mp le_rfl))
    (su c) cover


/-- At a known total, give the two expressions x + 0 and (−y) + (x+y).
The coincident endpoints here are deliberate. -/
theorem split_pair {a : Plane}
    (hx : Available J V U x) (hy : Available J V A y)
    (hs : Available J V (seg a) (x+y)) (cover : a ∈ U ⊔ A) :
    Available J V (seg a) x := by
  have h0 : Available J V (seg a) (0 : I → G) :=
    of_holds J (fun _ _ => View.holds_const _ _ _)
  have hm : Available J V A (-y) := hy.map Neg.neg
  have same : x + 0 = -y + (x+y) := by abel
  have eq := both_sides hx h0 hm hs same (by
    intro P
    have h := Cell.support_mono (Cell.seg_le.mpr cover) P
    rw [Cell.support_sup,PL.sup_apply] at h
    rw [max_self]
    rcases le_max_iff.mp h with l|r
    · exact le_max_of_le_left (le_min l le_rfl)
    · exact le_max_of_le_right (le_min r le_rfl))
  simpa using eq

theorem by_order {κ : Type} [LinearOrder κ] [Fintype κ] {a : Plane} {R : κ → Cell} {T : κ → Cell} {z : κ → I → G}
    (h : ∀ i, Available J V (T i) (z i))
    (total : Available J V (seg a) (fun v => ∑ i, z i v))
    (pass : ∀ i j, i < j → R i ≤ T j)
    (cover : ∀ i j, i < j → a ∈ T i ⊔ R i)
    (i : κ) : Available J V (seg a) (z i) := by
  intro E _ _ c W hw
  let tmp := fun i => View.copies (T i).vertices (z i ∘ c)
  have h' := (total.free c W hw).sup (Free.join (U := tmp) (fun i => free (h i) c W hw))
  refine h'.step (B := View.copies (seg a).vertices (z i ∘ c)) ?_ le_sup_right W le_rfl
  let W' := W ⊔ (View.copies (seg a).vertices ((fun v => ∑ i, z i v) ∘ c) ⊔ View.join tmp)
  have part (i : κ) : W'.center.HoldsOn (T i) (z i ∘ c) :=
    held (((View.le_join tmp i).trans le_sup_right).trans le_sup_right)
  have hs : W'.center.HoldsOn (seg a) (∑ i, z i ∘ c) := by
    rw [show (∑ i, z i ∘ c) = ((fun v => ∑ i, z i v) ∘ c) by
      funext v; simp only [Finset.sum_apply, Function.comp_apply]]
    exact held (le_sup_left.trans le_sup_right)
  have known : Line.Known J W' a (∑ i, z i ∘ c) :=
    Line.Known.held J (hs a (Cell.seg_le.mp le_rfl))
  exact Straight.extend_site (Straight.along_order T R (fun i => z i ∘ c)
    part pass cover univ known i (mem_univ i))



end Group

variable {κ : Type} [Fintype κ]

/-- Temporarily supply every coordinate, apply the local tuple map,
then forget the individual copies. -/
theorem tuple {z : κ → I → G} (h : ∀ i, Available J V U (z i)) :
    Available J V U (fun v i => z i v) := by
  intro E _ _ c W hw
  let tmp := fun i => View.copies U.vertices (z i ∘ c)
  have h' := Free.join (U := tmp) (fun i => free (h i) c W hw)
  refine h'.step (B := View.copies U.vertices ((fun v i => z i v) ∘ c))
    (copied ?_) le_sup_right W le_rfl
  intro t ht
  exact View.Holds.pi (fun i =>
    (View.has_copies ht (z i ∘ c)).holds.mono
      (((View.le_join tmp i).trans le_sup_right).trans le_sup_left))

/-- Closure of Ice comparisons removes the arbitrarily small error.
The resulting equality is on the very same enlarged table. -/
theorem unchanged [Finite I] [Nonempty I] (hx : Available J V U x)
    {s : Finset Plane} (h : ∀ P, (Cell.hull s).support P ≤ U.support P) :
    ∀ᶠ u in μ, J.center (V ⊔ View.copies s x) u = J.center V u := by
  let W := V ⊔ View.copies s x
  refine ((J.center_mono (show V ≤ W from le_sup_left)).and ?_).mono
    fun _ e => le_antisymm e.2 e.1
  simp only [J.fixed_center]
  apply J.closed.le (f := .var (PriceDescent.Live.of W.center.layout _ (Ice.center_live W)))
    (g := .var (PriceDescent.Live.of V.center.layout _ (Ice.center_live V)))
  intro δ hd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  have he : 1 / ((n+1 : ℕ) : ℝ) ≤ δ := by simpa using hn.le
  filter_upwards [hx.copies h (n+1) (Nat.succ_pos n)] with u hu
  change J.center W u ≤ J.center V u + _ at hu
  rw [J.fixed_center, J.fixed_center] at hu
  exact hu.trans (add_le_add_right he _)

theorem endpoint [Finite I] [Nonempty I] {v : Plane} (hx : Available J V (Cell.seg v) x) :
    ∀ᶠ u in μ, J.center (V ⊔ View.copy v x) u = J.center V u := by
  rw [← View.copies_singleton]
  exact hx.unchanged (by simp)

end Available

end UniformDigits.BinaryRead
end
