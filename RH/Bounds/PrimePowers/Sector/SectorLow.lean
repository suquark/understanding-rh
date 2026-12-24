module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Schedule.SectorFees
public import RH.Bounds.PrimePowers.Sensors.Read
public import RH.Bounds.PrimePowers.Sensors.Holds
public import RH.Digits.Arithmetic.Width
import all RH.Bounds.PrimePowers.Sensors.ProductFormula

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]
open NumberField Activation Graded
variable (Z : Kit K)
variable {L : Type} [Fintype L]
variable (i : ℚ →+* K) {s : Finset Nat.Primes}
variable (V : View Plane L) (S : Sensors (𝓞 ℚ) L)

open Sensors

/-- Take the maximum over every row of one signal before integrating.
A common cutoff therefore incurs one fee for that signal. -/
lemma by_signal (T : Sensors (𝓞 ℚ) L)
    {ι : Type} [Fintype ι] (x : ι → L → 𝓞 ℚ) (slot : S.I → ι) (same : ∀ j, x (slot j) = S.z j)
    (F : S.I → PL) (read : ∀ j, (T.bose V).Read (Signal.C (S.z j)) (F j))
    (p : ι → ℝ) (hp : ∀ a, 0 ≤ p a) {d : ℝ} (hd : 0 < d)
    (account : ∀ j (X : Plane), (S.tent j).W (X 0) ≤
      max (F j X) 0 + if d < X 0 then p (slot j) else 0)
    {t : ℝ} (ht : 0 < t) :
    Costs (plus Z) (point i V S t) (point i V T t) (∑ a, p a / d) := by
  let group (i : ι) := Option {j // slot j = i}
  let old (i : ι) : group i → PL := fun q => q.elim 0 fun j => F j.val
  let G (i : ι) := finSup (old i)
  let more (i : ι) : group i → PL :=
    fun q => q.elim (PL.const (-1)) fun j => (S.masks j.val).profile
  let D (i : ι) := finSup (more i)
  have gap (i) : D i 0 < G i 0 := by
    refine lt_of_lt_of_le ?_ (le_finSup (old i) none 0)
    rw [show D i = finSup (more i) from rfl,PL.finSup_apply,finSup_lt_iff]
    rintro (_ | j)
    · exact neg_one_lt_zero
    exact S.neg j.val
  have paid (i) : quote t (D i - G i)⁺ ≤ p i / d := by
    refine Tent.budget ht (hp i) hd fun X => ?_
    have hn := Tent.fee_nonneg (hp i) d (X 0)
    refine max_le (sub_le_iff_le_add'.mpr ?_) hn
    rw [show D i = finSup (more i) from rfl, PL.finSup_apply]
    apply finSup_le
    have zero : 0 ≤ G i X := le_finSup (old i) none X
    rintro (_ | ⟨j,hj⟩)
    · exact neg_one_lt_zero.le.trans (add_nonneg zero hn)
    · have le : F j ≤ G i := le_finSup (old i) (some ⟨j,hj⟩)
      subst i
      exact ((S.tent j).mask_profile X).le.trans
        ((account j X).trans (add_le_add (max_le (le X) zero) le_rfl))
  have hr (i : ι) : (T.bose V).Read (Signal.C (x i)) (G i) := by
    refine Bose.Read.finSup (f:=old i) ?_
    rintro (_ | ⟨k,hk⟩)
    · rw [show old i none = 0 from rfl,← Pair.pl_zero]
      exact .tap (.center _)
    · change (T.bose V).Read (Signal.C (x i)) (F k)
      rw [← hk,same]
      exact read k
  exact (cold_complete Z i V S T x G D gap hr
    (fun j => ⟨slot j,same j,le_finSup (more (slot j)) (some ⟨j,rfl⟩)⟩) ht).mono
    (Finset.sum_le_sum fun a _ => paid a)

/-- Lower the sensors of the first component while keeping an arbitrary
additional finite system. The allowance includes recovery of the dummy. -/
def Shared (U : ℝ) : Prop :=
  ∃ h R d : S.I → ℝ, (∀ j, 0 ≤ h j) ∧ (∀ j, 0 ≤ R j) ∧
    (∀ j l, WidthLE (S.z j l) (h j)) ∧ (∀ j, (S.tent j).ValidCut (d j)) ∧
    (∀ j x, x ≤ d j → (S.tent j).g x = (S.tent j).row x) ∧
    ∀ (T : Sensors (𝓞 ℚ) L) (a : ℝ), 0 ≤ a → ∀ t > 0,
      Costs (plus Z) (point i V (S ++ T) t)
        (point i V (S.lower (fun j => a * (h j + R j)) ++ T) t)
        (a * (U - 4 * ∑ j, exp (-R j) / d j))

end Certified.RationalRead.LocalBound.FiniteDemand
end
