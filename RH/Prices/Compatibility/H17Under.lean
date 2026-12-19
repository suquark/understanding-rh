module
public import RH.Prices.Compatibility.H17Move

/-! An inequality at any positive tolerance. Every closure operation
takes a finite union of the underlying requests. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open Filter
open scoped Classical
variable {A : Type*} {F : Filter A} {f g h l : A → ℝ}

def Under (F : Filter A) (f g : A → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ a in F, f a ≤ g a + δ

namespace Under
theorem always (ok : ∀ a, f a ≤ g a) : Under F f g :=
  fun _ hd => Eventually.of_forall fun a => (ok a).trans (le_add_of_nonneg_right hd.le)

theorem refl (F : Filter A) (f : A → ℝ) : Under F f f :=
  always (fun _ => le_rfl)

theorem trans (u : Under F f g) (v : Under F g h) : Under F f h := by
  intro δ hd
  filter_upwards [u _ (half_pos hd), v _ (half_pos hd)] with a p q
  linarith only [p,q]

theorem add (u : Under F f g) (v : Under F h l) :
    Under F (fun a => f a + h a) (fun a => g a + l a) := by
  intro δ hd
  filter_upwards [u _ (half_pos hd), v _ (half_pos hd)] with a p q
  linarith only [p,q]

theorem mul {c : ℝ} (u : Under F f g) (hc : 0 ≤ c) :
    Under F (fun a => c*f a) (fun a => c*g a) := by
  intro δ hd
  let t := δ/(c+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(c+1)=δ := div_mul_cancel₀ _ (by positivity)
  filter_upwards [u _ ht] with a p
  linarith only [mul_le_mul_of_nonneg_left p hc,ht',ht]

theorem sum {I : Type*} (s : Finset I) (f g : I → A → ℝ)
    (u : ∀ i ∈ s, Under F (f i) (g i)) :
    Under F (fun a => ∑ i ∈ s, f i a) (fun a => ∑ i ∈ s, g i a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact refl F _
  | @insert i s m ih =>
    simp only [Finset.sum_insert m]
    exact (u i (Finset.mem_insert_self ..)).add (ih fun j hj => u j (Finset.mem_insert_of_mem hj))

theorem total {I : Type*} [Fintype I] (f g : I → A → ℝ)
    (u : ∀ i, Under F (f i) (g i)) :
    Under F (fun a => ∑ i, f i a) (fun a => ∑ i, g i a) :=
  sum Finset.univ f g (fun i _ => u i)

theorem amend_after (u : Under F f g) (h l : A → ℝ)
    (ok : ∀ᶠ a in F, h a-l a ≤ f a-g a) : Under F h l := by
  intro δ hd
  filter_upwards [u _ hd,ok] with a e b
  linarith only [b,e]

theorem amend (u : Under F f g) (h l : A → ℝ) (ok : ∀ a, h a-l a ≤ f a-g a) :
    Under F h l := by
  intro δ hd
  filter_upwards [u _ hd] with a e
  linarith only [ok a,e]

end Under
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
