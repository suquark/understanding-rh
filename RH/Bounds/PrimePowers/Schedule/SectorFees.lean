module
public import RH.Bounds.PrimePowers.Sector.SectorCover
import all RH.Bounds.PrimePowers.Sensors.ProductFormula
public import RH.Coefficients.Bose.TapPL

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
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

lemma lower_cost (T : Sensors (𝓞 ℚ) L)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    ∀ t > 0, Costs (plus Z) (point i V (S ++ T) t) (point i V (S.lower p ++ T) t) (∑ j, p j / d j) := by
  intro t ht
  refine (fee_cost Z i V (S ++ T) (S.lower p ++ T) ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_).mono ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      change (T.tent i).W x ≤ max ((T.tent i).W x) 0 + (if 1 < x then 0 else 0)
      split <;> rw [add_zero] <;> exact le_max_left ..
  · simp [sum_append]

lemma peak_cost (T : Sensors (𝓞 ℚ) L)
    {p : ℝ} (hp : 0 ≤ p)
    (d : T.I → ℝ) (hd : ∀ i, (T.tent i).ValidCut (d i))
    (hl : ∀ i x, (T.tent i).W x ≤ p) :
    ∀ t > 0, Costs (plus Z) (point i V (S ++ T) t) (point i V S t) (∑ j, p / d j) := by
  intro t ht
  refine (fee_cost Z i V (S ++ T) S ht
    (Sum.elim (fun _ => 0) (fun _ => p)) (Sum.elim (fun _ => 1) d)
    (Sum.rec (fun _ => le_rfl) (fun _ => hp))
    (Sum.rec (fun _ => zero_lt_one) (fun i => (hd i).1)) ?_).mono ?_
  · rintro (i | i)
    · refine .inr ⟨_, S.has i, fun x => ?_⟩
      change (S.tent i).W x ≤ max ((S.tent i).W x) 0 + (if 1 < x then 0 else 0)
      split <;> rw [add_zero] <;> exact le_max_left ..
    · refine .inl (fun x => ?_)
      change (T.tent i).W x ≤ Tent.fee p (d i) x
      rw [Tent.fee]
      split_ifs with hx
      · exact hl i x
      · exact (hd i).nonpos (le_of_not_gt hx)
  · simp [sum_append]

end Certified.RationalRead.LocalBound.FiniteDemand
end
