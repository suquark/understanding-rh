module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.Disk
public import RH.Tensor.Planar.PatchLocal
public import RH.Tensor.Planar.PatchCrossing

/-!
# Patch rule

Every bounded-size patch with an arbitrary order on its designated legs
can be replaced by a short signed sum of disk patches of size linear
in the number of legs, with dyadic factors.

One division on all terminal tables produces a quotient and a remainder.
Read their digits at the two endpoint powers, using a decoder with
space for the whole boundary. The largest resulting exponent is 2Lw.
The expansion in `CanExpand` is exact, so it applies to any exterior.

This is a modular variant of the patch theorem in OpenAI,
*Exponential approximate stabilizer rank and Pauli tests for product
states*.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Patch

/-- Replacement summand with `s` legs. -/
structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ

namespace Piece

variable {s : ℕ}

/-- Integer-valued partition function, without the factor of `2^e`. -/
def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg

structure Bounds (t : Piece s) (K L w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((L:ℤ)+L)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : -(L:ℤ)*w < 2*t.e → t.e < L*w → ∀ v, (t.rule v).Small (1000*w)

end Piece

/-- All patches of size ≤ K and width w expand within given budgets. -/
def CanExpand (K L w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K L w) ∧
      ∀ x : Fin s → ℕ × ℕ, (G.partition r leg x : ℝ) =
        ∑ i, (2 : ℝ) ^ (t i).e * (t i).eval x

end Patch

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
