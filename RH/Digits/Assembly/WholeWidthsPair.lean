import RH.Digits.Assembly.WholeBase
import RH.Digits.Splitting.BinaryInitialSplit
import RH.Digits.Parameters.UniformPrice

/-! Each free vector determines exactly one complementary vector.
The upper and lower charges apply to the same assignment type. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Whole

theorem log_labels (n g : ℕ) :
    Real.log (Nat.card (Fin n → ZMod (2^g))) = (n:ℝ) * g * UniformPrice.c := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod, Nat.cast_pow, Real.log_pow,
    Nat.cast_pow, Real.log_pow, UniformPrice.c, Nat.cast_ofNat]
  ring

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]

variable {I X : Type} [AddCommGroup X]

def twoCopies (T : View Plane I) (A B : Plane) (x : I → X) : View Plane (I × X) :=
  T.comap Prod.fst ⊔
    (View.copy A Prod.snd ⊔ View.copy B (fun i => x i.1 - i.2))

variable [Finite I] [Nonempty I] [Finite X] {F : Filter (Obj K Plane → ℝ)}

theorem twoCopies_upper (rows : Direct.Table F) (T : View Plane I) (A B : Plane) (x : I → X)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in F, Direct.valueAt u (twoCopies T A B x) - Direct.valueAt u T ≤
      (‖A‖ + ‖B‖) * Real.log (Nat.card X) + ε := by
  have hx : T.center.HoldsOn (Cell.hull ∅) x :=
    View.holdsOn_hull_iff.mpr (fun _ h => (Finset.notMem_empty _ h).elim)
  simpa only [twoCopies, BinaryInitial.bitDivision, Finset.empty_union, View.copies_singleton,
    Cell.hull_empty, Cell.width_zero, sub_zero, Cell.hull_singleton, Cell.width_seg, add_mul] using
    BinaryInitial.direct_bit rows T ∅ {A} {B} x hx he

/-- The zero-sum shares give this lower bound for any old records.
In particular it is unchanged when the permuted word is already present. -/
theorem twoCopies_lower (J : Ice G K) (T : View Plane I) (A B : Plane) (x : I → X) :
    ∀ᶠ u in G, (Cell.hull {A,B}).width * Real.log (Nat.card X) ≤
      J.center (twoCopies T A B x) u - J.center T u := by
  simpa only [twoCopies, BinaryInitial.bitDivision, Finset.empty_union, View.copies_singleton,
    Finset.singleton_union] using BinaryInitial.bit_lower J T ∅ {A} {B} x

end UniformDigits.Whole
