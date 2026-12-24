-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Schedule.TermBlocks
import RH.Bounds.PrimePowers.Transfer.TermHot
import RH.Bounds.PrimePowers.Transfer.UnitedSplitPrice

/-! The two plans may have different mesh sizes. The long sensors use
the original short labels, which are covered by their own zero-offset masks.
Each comparison allows an arbitrary task column for the requested sector. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampGeo.Split
open Thermal.Witness Activation Graded Gain Primes Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
  {L : Type} [Fintype L] (V : View Plane L) (S A C : Sensors (𝓞 ℚ) L)
  {l r : ℕ} {x y : ℝ} {d u : A.I → ℝ} {e w : C.I → ℝ}
  {P : ∀ j, Grid l (d j) (u j)} {Q : ∀ j, Grid r (e j) (w j)}
  (plans₁ : ∀ j, Plan (A.tent j) (P j) x)
  (plans₂ : ∀ j, Plan (C.tent j) (Q j) y)

set_option maxHeartbeats 950000 in
theorem local_pair (D : Finset Nat.Primes) (p : ↥D) {t : ℝ} (ht : 0 < t)
    {a : ℚ} (ha : 0 < a) (θ₁ : Values plans₁) (θ₂ : Values plans₂)
    (first_window : ∀ j, (A.tent j).Window (d j) (u j) x)
    (second_window : ∀ j, (C.tent j).Window (e j) (w j) y)
    (tagA : ∀ b : ℚ, 0 < b → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
      RampTags.Requests V S v A.z (fun j => (P j).ticket (A.tent j) v.resPrime) b)
    (tagBoth : ∀ b : ℚ, 0 < b → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
      RampTags.Requests V (S ++ A) v (A ++ C).z
        (sumTicket (fun j => (P j).ticket (A.tent j) v.resPrime)
          (fun j => (Q j).ticket (C.tent j) v.resPrime)) b)
    (covered₁ : ∀ j, RampTags.Covered p.val t ((plans₁ j).atPrice (θ₁ j))
      ((plans₁ j).atPrice (plans₁ j).zero) ((P j).ticket (A.tent j) p.val))
    (covered₂ : ∀ j, RampTags.Covered p.val t ((plans₂ j).atPrice (θ₂ j))
      ((plans₂ j).atPrice (plans₂ j).zero) ((Q j).ticket (C.tent j) p.val)) :
    let T₁ := group plans₁ θ₁
    let T₂ := group plans₂ θ₂
    let B₁ := group plans₁ (start plans₁)
    let B₂ := group plans₂ (start plans₂)
    (∀ᶠ z : ℝ in atTop, ∀ k (P₀ : Probe.Column K), Costs (Probe.series Z)
      (fun _ : Unit => localOnTask i V (S ++ T₁) D z (t/z) k p P₀)
      (fun j v => point i V (S ++ B₁) z j v.2) (2*(a:ℝ))) ∧
    (∀ᶠ z : ℝ in atTop, ∀ k (P₀ : Probe.Column K), Costs (Probe.series Z)
      (fun _ : Unit => localOnTask i V (S ++ (T₁ ++ T₂)) D z (t/z) k p P₀)
      (fun j v => point i V (S ++ (B₁ ++ B₂)) z j v.2) (2*(a:ℝ))) := by
  intro T₁ T₂ B₁ B₂
  constructor
  · exact RampTags.direct_onTask Z i V D p ht ha S T₁
      (κ:=fun _ => Index l) (fun j => (P j).ticket (A.tent j) p.val)
      B₁.tent d (fun v hv => by rw [←hv]; exact tagA a ha v (hv.symm ▸ p.prop))
      (fun j => (plans₁ j).cut (θ₁ j) (first_window j)) covered₁
  let : ∀ j : (T₁ ++ T₂).I, Finite (indices l r j) := by
    rintro (j|j)
    · exact inferInstanceAs (Finite (Index l))
    exact inferInstanceAs (Finite (Index r))
  refine RampTags.direct_with_base Z i V D p ht ha S A (T₁ ++ T₂)
    (κ:=fun j => indices l r j) (sumTicket
      (fun j => (P j).ticket (A.tent j) p.val)
      (fun j => (Q j).ticket (C.tent j) p.val)) (B₁ ++ B₂).tent (Sum.elim d e)
    ?_ (fun v hv => by rw [←hv]; exact tagBoth a ha v (hv.symm ▸ p.prop)) ?_ ?_
  · intro j
    refine ⟨B₁.tent j,((B₁.has j).inl B₂).inr S,fun s => ?_⟩
    rcases le_or_gt ((A.tent j).W s) 0 with hs|hs
    · exact le_max_of_le_right hs
    exact le_max_of_le_left ((plans₁ j).anchor (plans₁ j).zero hs)
  · rintro (j|j)
    · exact (plans₁ j).cut (θ₁ j) (first_window j)
    exact (plans₂ j).cut (θ₂ j) (second_window j)
  rintro (j|j)
  · exact covered₁ j
  exact covered₂ j

end RampGeo.Split
end
