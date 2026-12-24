module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Tensor
public import RH.Tensor.Cost.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Only the two original price interfaces. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real
open scoped Classical
namespace Certified.Kit.LocalSheet

namespace Pose
variable {I : Type}
def Between (d : I → I → ℝ) (a b z : I) (t : ℝ) :=
  d a z = t*d a b ∧ d z b = (1-t)*d a b

end Pose

variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : I → I → ℝ}

/-- A row assigns a real cost to a layout with a nonzero tensor.
All inequalities for finitely many tensors must be available on the same row.
One wire of alphabet size n costs rate * log n up to σ. -/
structure Quotation (G : Filter Ω) (v : AbsoluteValue K ℝ) (rate : I → I → ℝ) where
  money : ∀ {Y : Type} [Finite Y], Layout I Y → (Y → K) → Ω → ℝ
  σ : ℝ
  loss : ℝ
  slack_nn : 0 ≤ σ
  loss_nn : 0 ≤ loss
  self : ∀ a, rate a a = 0
  comm : ∀ a b, rate a b = rate b a
  comap : ∀ {Y A : Type} [Finite Y] [Finite A] (L : Layout I A) (e : Y ≃ A) (T : Y → K) (w),
    money (L.comap e) T w = money L (T ∘ e.symm) w
  product : ∀ {Y R : Type} [Finite Y] [Finite R] (L : Layout I Y) (M : Layout I R)
    {T : Y → K} {U : R → K}, T ≠ 0 → U ≠ 0 → ∀ᶠ w in G,
    money (L.prod M) (tmul T U) w = money L T w + money M U w
  wired : ∀ (a b : I) (J : Type) [Finite J] [Nonempty J],
    ∀ᶠ w in G, |money (Layout.wire a b J) (wire J K) w - rate a b * log (Nat.card J)| ≤ σ
  power : ∀ {Y : Type} [Finite Y] (L : Layout I Y) {T : Y → K}, T ≠ 0 → ∀ n : ℕ,
    ∀ᶠ w in G, money (L.pow n) (tpow T n) w = n * money L T w
  bounded : ∀ {Y : Type} [Finite Y] (L : Layout I Y) {T : Y → K}, T ≠ 0 →
    ∃ c : ℝ, ∀ᶠ w in G, |money L T w| ≤ c
  via_table : ∀ {Y R A : Type} [Finite Y] [Finite R] [Fintype A]
    {L : Layout I Y} {M : Layout I R} (N : Layout I A) {T : Y → K} {U : R → K},
    T ≠ 0 → U ≠ 0 → ∀ (f : R × A → Y) (g : R × A → K),
      (M.prod N).Local L f → (M.prod N).Pure g → (∀ q, v (g q) ≤ 1) →
      (∀ i, U i = ∑ j, T (f (i,j)) * g (i,j)) →
      ∀ᶠ w in G, money M U w ≤ money L T w
  sum_hit : ∀ {Y : Type} [Finite Y] (L : Layout I Y) (t : Bool → Y → K),
    (∑ j, t j) ≠ 0 → ∀ᶠ w in G, ∃ j, t j ≠ 0 ∧
      money L (∑ j, t j) w ≤ money L (t j) w + loss

end Certified.Kit.LocalSheet
end
