module
public import RH.Bounds.PrimePowers.Transfer.UnitedSplitPrice

/-! A shared list of old sensors and two blocks with independent grids.
Each block keeps its own peak, offsets, and reference fee. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes NumberField
open scoped Classical
namespace RampGeo.Split
variable {L I : Type} [Fintype I] {M P₁ P₂ : ℝ} {N₁ N₂ : ℕ}
  (S : Sensors (𝓞 ℚ) L) {T U : Sensors (𝓞 ℚ) L}
  {lo₁ hi₁ : T.I → ℝ} {lo₂ hi₂ : U.I → ℝ}
  {B₁ : ∀ j, Grid N₁ (lo₁ j) (hi₁ j)} {B₂ : ∀ j, Grid N₂ (lo₂ j) (hi₂ j)}
  (plans₁ : ∀ j, Plan (T.tent j) (B₁ j) P₁) (plans₂ : ∀ j, Plan (U.tent j) (B₂ j) P₂)

def offer_pair (θ : Values plans₁) (φ : Values plans₂) :
    ListOf (S ++ (group plans₁ (start plans₁) ++ group plans₂ (start plans₂))) :=
  Sum.rec (fun j => Prices.fixed (S.tent j))
    (Sum.rec (fun j => (plans₁ j).prices (θ j)) (fun j => (plans₂ j).prices (φ j)))

lemma priced_pair (θ : Values plans₁) (φ : Values plans₂) :
    repriced (S ++ (group plans₁ (start plans₁) ++ group plans₂ (start plans₂)))
      (offer_pair S plans₁ plans₂ θ φ) = S ++ (group plans₁ θ ++ group plans₂ φ) := by
  have eq : (fun j => (offer_pair S plans₁ plans₂ θ φ j).tent) =
      (S ++ (group plans₁ θ ++ group plans₂ φ)).tent := by
    funext j
    rcases j with j | j | j <;> rfl
  unfold repriced
  rw [eq]
  rfl

lemma dummy_pair (θ : Values plans₁) (φ : Values plans₂) (z : ℝ) :
    (repriced (S ++ (group plans₁ (start plans₁) ++ group plans₂ (start plans₂)))
      (offer_pair S plans₁ plans₂ θ φ)).dummy z = S.dummy z + (T.dummy z + U.dummy z) := by
  rw [priced_pair,Bose.Paper.dummy_append,Bose.Paper.dummy_append]
  apply congrArg (S.dummy z + ·)
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun j _ => (plans₁ j).dummy _ _))
    (Finset.sum_congr rfl (fun j _ => (plans₂ j).dummy _ _))

lemma balance_pair (θ : I → Values plans₁) (φ : I → Values plans₂)
    (θ₀ : Values plans₁) (φ₀ : Values plans₂)
    (count : (Fintype.card I:ℝ) = M)
    (mean₁ : ∀ j k, (∑ p, (θ p j).val k) = M * (θ₀ j).val k)
    (mean₂ : ∀ j k, (∑ p, (φ p j).val k) = M * (φ₀ j).val k) :
    Average (S ++ (group plans₁ (start plans₁) ++ group plans₂ (start plans₂)))
      (fun p => offer_pair S plans₁ plans₂ (θ p) (φ p))
      (offer_pair S plans₁ plans₂ θ₀ φ₀) M := by
  have left := balance S plans₁ θ θ₀ count mean₁
  have right := balance S plans₂ φ φ₀ count mean₂
  rintro (j | j | j)
  · exact left (.inl j)
  · exact left (.inr j)
  · exact right (.inr j)

end RampGeo.Split
