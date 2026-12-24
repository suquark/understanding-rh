module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Sector.SectorCover
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Coefficients.Bose.TapPL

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

lemma fee_cost (T : Sensors (𝓞 ℚ) L) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ a, 0 ≤ p a) (hd : ∀ a, 0 < d a)
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ if d j < x then p j else 0) ∨
      ∃ τ, T.Has (S.z j) τ ∧ ∀ x,
        (S.tent j).W x ≤ max (τ.W x) 0 + if d j < x then p j else 0) :
    Costs (plus Z) (point i V S t) (point i V T t) (∑ a, p a / d a) := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧
      ∀ x, (S.masks i).profile x ≤ max (g x) 0 + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, fun x => by simpa [masks,Tent.fee] using h (x 0)⟩
    · refine ⟨_, Has.read V h, ?_⟩
      exact fun x => by simpa [masks,Tent.fee] using h' (x 0)
  choose g hr h using aux
  have hz (j : S.I) : (T.bose V).Read (Signal.C (S.z j)) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  have gap (j : S.I) : (S.masks j).profile 0 < (g j ⊔ 0) 0 :=
    (S.neg j).trans_le (le_max_right ..)
  refine (cold_complete Z i V S T S.z (fun j => g j ⊔ 0) (fun j => (S.masks j).profile)
    gap (fun j => (hr j).sup (hz j)) (fun j => ⟨j,rfl,le_rfl⟩) ht).mono ?_
  refine Finset.sum_le_sum fun j _ => ?_
  exact Tent.budget ht (hp j) (hd j)
    (fun x => max_le (sub_le_iff_le_add'.mpr (h j x)) (Tent.fee_nonneg (hp j) _ _))

lemma point_mono {S T : Sensors (𝓞 ℚ) L} {t : ℝ} (ht : 0 < t)
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ y, T.Has (S.z j) y ∧
      ∀ x, (S.tent j).W x ≤ max (y.W x) 0) :
    Costs (plus Z) (point i V S t) (point i V T t) 0 := by
  simpa using fee_cost Z i V S T ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)

lemma append_mono {T T' : Sensors (𝓞 ℚ) L} {t : ℝ} (ht : 0 < t)
    (h : ∀ j, (∀ x, (T.tent j).W x ≤ 0) ∨ ∃ u, T'.Has (T.z j) u ∧
      ∀ x, (T.tent j).W x ≤ max (u.W x) 0) :
    Costs (plus Z) (point i V (S ++ T) t) (point i V (S ++ T') t) 0 := by
  apply point_mono Z i V ht
  rintro (j | j)
  · exact .inr ⟨_, (S.has j).inl _, fun _ => le_max_left ..⟩
  rcases h j with h | ⟨_, h, h'⟩
  · exact .inl h
  · exact .inr ⟨_, h.inr _, h'⟩

lemma append_le {T : Sensors (𝓞 ℚ) L} {t : ℝ} (ht : 0 < t)
    (h : ∀ j x, (T.tent j).W x ≤ 0) :
    Costs (plus Z) (point i V (S ++ T) t) (point i V S t) 0 := by
  apply point_mono Z i V ht
  rintro (j | j)
  · exact .inr ⟨_, S.has j, fun _ => le_max_left ..⟩
  · exact .inl (h j)

end Certified.RationalRead.LocalBound.FiniteDemand
end
