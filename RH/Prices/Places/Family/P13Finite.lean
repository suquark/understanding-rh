-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Unified.RationalColumns
public import RH.Prices.Places.Slopes.RationalSites

/-! Simultaneous finite tests for the actual P13 laws. Prices here use
natural logarithms. The number in a scalar test is the signed exponent
of p in the absolute value, so v_p(p) = 1 gives exponent -1. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel Schanuel.TensorPrice
open Filter Topology
open scoped Classical

inductive LocalTest (A : Type*) where
  | one (x : A)
  | bounds (x : A) (k : ℤ)
  | product (x y z : A)
  | scalar (x y : A) (k : ℤ)
  | kernel (x y : A)
  | binary (x y z shared : A)

def LocalTest.loss {A : Type*} (p : ℕ) (H P : A → ℝ) : LocalTest A → ℝ
  | .one x => |P x - 0|
  | .bounds x k => max (k * Real.log p - P x) (P x - (H x + k * Real.log p))
  | .product x y z => |P z - (P x + P y)|
  | .scalar x y k => |P y - (k * Real.log p + P x)|
  | .kernel x y => P y - P x
  | .binary x y z a => P z - (max (P x) (P y) + P a)

variable {K : Type} [Field K] [NumberField K]

abbrev sharedBit (K : Type) [Field K] (s : Finset Plane) : Obj K Plane :=
  ticket (Layout.shared (Subtype.val : s → Plane) (Fin 2)) (shared s (Fin 2) K)

/-- Legal local tests. Zero tensors always have the separate value bottom
and therefore need no real coordinate. -/
inductive AtPrime (B : Finset Plane) (v : FinPlace K) : LocalTest (Obj K Plane) → Prop where
  | one : AtPrime B v (.one 1)
  | bounds {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)
      (sub : L.supp ⊆ B) (x : X) (nz : T x ≠ 0)
      (top : ∀ y, v.reading (T y) ≤ v.reading (T x)) (k : ℤ)
      (exp : WithZero.log (v.reading (T x)) = k) :
      AtPrime B v (.bounds (ticket L T) k)
  | product {X Y : Type} [Finite X] [Finite Y] (L : Layout Plane X) (M : Layout Plane Y)
      (T : X → K) (U : Y → K) (a : T ≠ 0) (b : U ≠ 0) :
      AtPrime B v (.product (ticket L T) (ticket M U)
        (ticket (L.prod M) (Tensor.tmul T U)))
  | scalar {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) (c : K)
      (a : T ≠ 0) (b : c ≠ 0) (k : ℤ)
      (exp : WithZero.log (v.reading c) = k) :
      AtPrime B v (.scalar (ticket L T) (ticket L (c • T)) k)
  | kernel {X Y : Type} [Fintype X] [Finite Y] (L : Layout Plane X) (M : Layout Plane Y)
      (T : X → K) (U : Y → K) (a : T ≠ 0) (b : U ≠ 0)
      (f : X × Y → K) (hf : (L.prod M).Pure f) (hi : ∀ i, v.reading (f i) ≤ 1)
      (eq : ∀ y, U y = ∑ x, T x * f (x,y)) :
      AtPrime B v (.kernel (ticket L T) (ticket M U))
  | binary {X : Type} [Finite X] (L : Layout Plane X) (T U : X → K)
      (s : Finset Plane) (hs : s.Nonempty) (sub : s ⊆ B) (hl : L.supp ⊆ s)
      (a : T ≠ 0) (b : U ≠ 0) (c : T + U ≠ 0) :
      AtPrime B v (.binary (ticket L T) (ticket L U) (ticket L (T+U)) (sharedBit K s))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Setting
end
