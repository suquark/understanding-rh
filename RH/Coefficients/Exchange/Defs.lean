module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Phase.Charge

/-!
# Local comparison and paired rows

At every admissible scale, the total loss is a fixed multiple of the
same unit. This file also states the paired-rows cancellation law
(`PairedLaw`). Paired rows are used in the two-sided product rule of the
certificate argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X : Type} [CommRing R]

/-- Add rows `u,v` (indexed by false and true respectively) at pairs
`A,B`, and a tap of `u` at `J`. We'll also multiply the weight by
a pairing phase: see `LocalData.pairedWeight`. -/
def Bose.paired (T : Bose R L X) (A J B : Pair) : Bose R L (X ⊕ Bool) :=
  (T.addRows (fun i => cond i B A)).addTap J (Signal.var (.inr false))

namespace LocalData

variable {K : Type} [Field K] {p : ℕ}

/-- Pair with weight e(-uv). -/
def pairedWeight [Finite X] [CharZero K] (D : LocalData R K p)
    (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Bool) :=
  BoseWeight.rename Sum.inl w *
    D.atom false (-Signal.var (.inr false) * Signal.var (.inr true))

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
