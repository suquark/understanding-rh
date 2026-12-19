module
public import RH.Prices.Station.TrialWidth
public import RH.Prices.Station.TrialAffine
public import RH.Prices.Views.Restrictions

/-! Interpolate three placements of a finite collection of sites.
    All values are on a single finite table. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] (Z : Kit K)

theorem interpolate {A : Type} [Nonempty A] (x : Obj K A) (f g h : A → Plane)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (at_leg : ∀ i, h i = a • f i + b • g i)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in trial Z, p (Obj.map h x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + δ := by
  have eq : h = a • f + b • g := funext at_leg
  have ln : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [trial_blend Z x f g ha hb (mul_pos pos ln)] with p hp
  rw [eq]
  apply le_of_mul_le_mul_right _ ln
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  exact hp

/-- All prices are in bits. Each of the four laws concerns the same row
in a finite test. Convexity and copy prices may have any positive error. -/
structure Table (G : Filter (Obj K Plane → ℝ)) : Prop extends Products G where
  label : ∀ {I : Type} [Fintype I] [Nonempty I] (f : I → Plane) (A : Type)
    [Finite A] [Nonempty A] {δ : ℝ}, 0 < δ → ∀ᶠ p in G,
    |p (Raw.label K f A).obj * log 2 - Flat.width (Finset.univ.image f) * log (Nat.card A)| ≤ δ
  mix : ∀ {A : Type} [Nonempty A] (x : Obj K A) (f g : A → Plane) {a b : ℝ},
    0 ≤ a → 0 ≤ b → a+b=1 → ∀ {δ : ℝ}, 0 < δ →
    ∀ᶠ p in G, p (Obj.map (a • f + b • g) x) ≤
      a * p (Obj.map f x) + b * p (Obj.map g x) + δ

theorem trial_table : Table (trial Z) where
  res := trial_res Z
  mul := trial_mul Z
  label f A _ _ _ hd := trial_label Z f A hd
  mix x f g a b ha hb _ _ pos := interpolate Z x f g (a • f + b • g) ha hb (fun _ => rfl) pos

end Certified.Watch.Direct
end
