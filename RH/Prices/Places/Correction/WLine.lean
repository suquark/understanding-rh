module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real constants need not be independent. During elimination we only divide
    by a nonzero coefficient. Every coordinate has one value throughout. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open scoped Classical
open Filter
variable {X Ω : Type*}

inductive Line (X : Type*) where
  | var (i : X)
  | fixed (a : ℝ)
  | sub (f g : Line X)
  | mul (a : ℝ) (f : Line X)

namespace Line

@[simp] def val (x : X → ℝ) : Line X → ℝ
  | .var i => x i
  | .fixed a => a
  | .sub f g => val x f - val x g
  | .mul a f => a * val x f

@[simp] def slope (i : X) : Line X → ℝ
  | .var j => if j = i then 1 else 0
  | .fixed _ => 0
  | .sub f g => slope i f - slope i g
  | .mul a f => a * slope i f

def keys : Line X → Finset X
  | .var i => {i}
  | .fixed _ => ∅
  | .sub f g => keys f ∪ keys g
  | .mul _ f => keys f

def size : Line X → ℝ
  | .var _ => 1
  | .fixed _ => 0
  | .sub f g => size f + size g
  | .mul a f => |a| * size f

lemma size_nn (f : Line X) : 0 ≤ f.size := by
  induction f with
  | var => exact zero_le_one
  | fixed => exact le_rfl
  | sub _ _ x y => exact add_nonneg x y
  | mul _ _ x => exact mul_nonneg (abs_nonneg _) x

lemma support (f : Line X) {i : X} (hn : i ∉ f.keys) : f.slope i = 0 := by
  induction f with
  | var => simp_all [keys,eq_comm]
  | fixed => simp
  | sub f g ih jh => simp only [keys,Finset.mem_union,not_or] at hn; simp [ih hn.1,jh hn.2]
  | mul a f ih => simp [ih hn]

lemma limited (f : Line X) {x y : X → ℝ} {ε : ℝ} (close : ∀ i, |x i-y i| ≤ ε) :
    |f.val x-f.val y| ≤ f.size*ε := by
  induction f with
  | var i => simpa only [size,val,one_mul] using close i
  | fixed => simp [size]
  | sub f g ih jh =>
    simp only [val,size,add_mul]
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add ih jh)
  | mul a f ih =>
    simp only [val,size,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

lemma move (f : Line X) (i : X) (x : X → ℝ) (t : ℝ) :
    f.val (Function.update x i t) = f.val x + f.slope i * (t-x i) := by
  induction f with
  | var j =>
    by_cases e : j = i
    · simp [e]
    simp [e]
  | fixed => simp
  | sub f g ih jh => simp only [val,slope,ih,jh]; ring
  | mul a f ih => simp only [val,slope,ih]; ring

lemma independent (f : Line X) (x y : X → ℝ) (fixed : ∀ i, f.slope i = 0 ∨ x i = y i) :
    f.val x = f.val y := by
  suffices ∀ s : Finset X, ∀ z : X → ℝ, (∀ i, f.slope i = 0 ∨ z i = y i) →
      (∀ i ∈ f.keys, i ∉ s → z i = y i) → f.val z = f.val y from
    this f.keys x fixed (fun _ h t => (t h).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z _ h
    have eq : ∀ g : Line X, (∀ i ∈ g.keys, z i = y i) → g.val z = g.val y := by
      intro g
      induction g with
      | var => simp [keys]
      | fixed => simp
      | sub f g ih jh =>
        intro a
        rw [val,val,ih (fun _ hi => a _ (Finset.mem_union_left _ hi)),
          jh (fun _ hi => a _ (Finset.mem_union_right _ hi))]
      | mul _ _ ih => intro a; rw [val,val,ih a]
    exact eq f (fun i hi => h i hi (by simp))
  | @insert i s _ ih =>
    intro z p h
    have same : f.val (Function.update z i (y i)) = f.val z := by
      rcases p i with e|e <;> simp [move,e]
    rw [← same]
    apply ih
    · intro j
      by_cases e : j = i
      · exact Or.inr (by simp [e])
      simpa [Function.update_of_ne e] using p j
    intro j hj r
    by_cases e : j = i
    · simp [e]
    rw [Function.update_of_ne e]
    exact h j hj (by simp [e,r])
end Line

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
end
