module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.RatIntegerLine

public import RH.Digits.Arithmetic.Defs
import RH.Digits.Arithmetic.Basic
import RH.Digits.Arithmetic.Box

/-!
# Arithmetic data for the catalyst

Over ℚ the set of possible values fits in one integer interval. Take
a second interval for the common interpolation index and a third for
the independent signal. Their product and sum bounds are exact.
-/

open Filter Real

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- * `B`: amplifier copy count;
* `W`: allowed output values;
* `C`: shared interpolation scalars (enough points for all `B` copies);
* `Z`: catalyst box;
* `Z'`: enlarged box for the affine combinations.

`C` and `W` are also finite subsets in the same ring to simplify notation. -/
public structure Box (R : Type*) [CommRing R] where
  B : ℕ
  W : Finset R
  C : Finset R
  Z : Finset R
  Z' : Finset R
  pos : 0 < B
  nonempty_W : W.Nonempty
  nonempty_Z : Z.Nonempty
  zero_notMem_C : 0 ∉ C
  card : B * (W.card - 1) < C.card
  affine (z : Z) (c : C) (w : W) : (z : R) + (c : R) * (w : R) ∈ Z'

public section
namespace Box

variable {R : Type*} [CommRing R] (b : Box R)

theorem nonempty_C : b.C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) b.card)

instance : Nonempty b.C := b.nonempty_C.to_subtype
instance : Nonempty b.W := b.nonempty_W.to_subtype
instance : Nonempty b.Z := b.nonempty_Z.to_subtype

/-- A catalyst plus the output times the shared scalar, in the enlarged alphabet. -/
@[expose] def line (z : b.Z) (c : b.C) (w : b.W) : b.Z' := ⟨_, b.affine z c w⟩
instance : Nonempty b.Z' := by
  obtain ⟨z⟩ := (inferInstance : Nonempty b.Z)
  obtain ⟨c⟩ := (inferInstance : Nonempty b.C)
  obtain ⟨w⟩ := (inferInstance : Nonempty b.W)
  exact ⟨b.line z c w⟩

end Box

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
