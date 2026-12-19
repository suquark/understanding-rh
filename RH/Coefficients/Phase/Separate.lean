module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Phase.Paired
public import RH.Coefficients.Phase.Phase
public import RH.Coefficients.Exchange.Defs
public import RH.Coefficients.Phase.Defs
import RH.Coefficients.Phase.Charge
import RH.Coefficients.Phase.Exp
import RH.Coefficients.Bose.ShiftBasic
import RH.Coefficients.Bose.Basic

/-!
# Separating phases

In the paired system we can replace

    exp(x y) exp(-uv)

with

    exp(-uv) exp(x v) exp(y u)

when the shifts are available as taps.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]

namespace LocalData

private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.atom false x) =
      D.atom false (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_atom false hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, atom_apply, image_apply]

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X)

local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- Weight with two separated phases. -/
@[expose]
public def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.atom false (ι x * V) * D.atom false (ι y * U)

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
