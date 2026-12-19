import RH.Geometry.Reflection.Geometry.DirectFit
import RH.Geometry.Reflection.Lanes.GateAmount
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open scoped Classical
open Filter Topology
noncomputable section
universe u
namespace ShortMirror
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
variable {K S : Type} [Field K]

def Earn (i j : Plane → S) (W D T : Obj K S) (M : ℝ) (cut : ℕ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ x y z t : Obj K Plane,
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0 ∧ ∃ k n : ℕ, 0 < k ∧ cut < n ∧
    (D^k * Obj.map i y * Obj.map j t * T^n).Res (W^k * Obj.map i x * Obj.map j z) ∧
    ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ u in G,
      J.score u y + J.score u t + n*M + k*σ < J.score u x + J.score u z

/-- One shared bit from the two pages and d copies of the target.
The single-site test uses d = 1. The two-page test uses d = 0. -/
def Cover (i j : Plane → S) (T : Obj K S) (s : Finset S) : Prop :=
  ∃ (a b : Obj K Plane) (d : ℕ) (C : ℝ), a ≠ 0 ∧ b ≠ 0 ∧
    (∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ u in G, J.score u a + J.score u b ≤ C) ∧
    (Obj.map i a * Obj.map j b * T^d).Res (Raw.label K (Subtype.val : s → S) (Fin 2)).obj

/-- The two pages meet at z. For each site x, supply its wire either on
the first list at g x, the second at f x, or with d x extra targets. -/
def Feed (K S : Type) [Field K] : Prop := ∀ {i j : Plane → S} {T : Obj K S} (_nt : T ≠ 0) (z : Plane) (_eq : i z = j z)
    (g f : S → Option Plane) (d : S → ℕ) {s : Finset S}
    (_h : ∀ x ∈ s, (∃ y, g x = some y ∧ x = i y) ∨ (∃ y, f x = some y ∧ x = j y) ∨
      (T^d x).Res (Raw.edge K x (i z) (Fin 2)).obj) ,
    Cover.{u} i j T s


end ShortMirror
