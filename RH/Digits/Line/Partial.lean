module
public import RH.Digits.Line.Move
import Mathlib.Tactic.Linarith

/-! The cost of a running sum on a ray is at most the distance to its last site times the logarithm of the alphabet size. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

open Schanuel TensorPrice Certified.Watch Direct
variable {k E F G : Type} [Field k] [Finite E] [Nonempty E]
  {V : View Plane E} {ν : Filter (Obj k Plane → ℝ)}
variable {ι : Type} [AddCommGroup G] [Finite G]

/-- Starting with w at the origin of a ray, add each available
summand at its location. Only the distance to the last site matters. -/
theorem partial_sum (R : Width.Reading ν) (hv : V.Separates) (a e : Plane) (t : ι → ℝ) (x : ι → E → G)
    (s : Finset ι) {w : E → G} (hw : V.Holds a w)
    {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ b ∧ V.Holds (point a e (t i)) (x i))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in ν, seat p (V ⊔ View.copy (point a e b) (w + ∑ i ∈ s, x i)) ≤
      seat p V + dist a (point a e b) * log (Nat.card G) + δ := by
  induction s using Finset.strongInductionOn generalizing b δ with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty|non
    · rw [empty,Finset.sum_empty,add_zero]
      exact send R a _ hv hw hd
    obtain ⟨i,hi,far⟩ := s.exists_max_image t non
    obtain ⟨lo,hb',at_i⟩ := hr i hi
    let y := w + ∑ j ∈ s.erase i, x j
    let Z := V ⊔ View.copy (point a e (t i)) y
    have hold : Z.Holds (point a e (t i)) y :=
      (label y).mono le_sup_right
    have arrive := hold.map₂ (at_i.mono le_sup_left) (· + ·)
    have send_y : Z.Holds (point a e (t i)) (w + ∑ j ∈ s, x j) := by
      rw [← Finset.sum_erase_add _ _ hi,← add_assoc]
      exact arrive
    have first := ih _ (Finset.erase_ssubset hi) lo (fun j hj => by
      have h := Finset.mem_of_mem_erase hj
      exact ⟨(hr j h).1,far j h,(hr j h).2.2⟩) (half_pos hd)
    have last := send R _ (point a e b) (hv.mono le_sup_left) send_y (half_pos hd)
    have weaken : V ⊔ View.copy (point a e b) (w + ∑ j ∈ s, x j) ≤
        Z ⊔ View.copy (point a e b) (w + ∑ j ∈ s, x j) :=
      sup_le_sup_right le_sup_left _
    filter_upwards [first,last,seat_mono R weaken] with p f l m
    change seat p Z ≤ _ at f
    rw [← cost_add lo hb' a e]
    linarith only [m,l,f]


end UniformDigits.Line
end
