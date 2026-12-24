-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Coefficients.Net.NetMiddle
public import RH.Bounds.PrimePowers.Transfer.TermStart
public import RH.Bounds.PrimePowers.Transfer.TermMiddle
public import RH.Geometry.Sharing.Models.PaperLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampTags
open Thermal.Witness Activation Graded Gain Primes Bose.Paper Panel Window
variable {K : Subfield ℂ} [NumberField K]
variable {L : Type} [Fintype L]
variable [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)

theorem direct_background (V : View Plane L) :
  ∀ (s : Finset Nat.Primes) (p : s) {c : ℝ}, 0 < c →
    ∀ {a : ℚ}, 0 < a →
    ∀ (S A T : Sensors (𝓞 ℚ) L) {κ : T.I → Type} [∀ j, Finite (κ j)]
      (B : ∀ j, κ j → TagRequest)
      (Y : T.I → Tent) (d : T.I → ℝ),
      (∀ j, A.Has (S.z j) (S.tent j)) →
      (∀ j, ∃ W, (S ++ {T with tent := Y}).Has (A.z j) W ∧
          ∀ x, (A.tent j).W x ≤ max (W.W x) 0) →
      (∀ v : FinPlace ℚ, v.resPrime = p.val → Requests V A v T.z B a) →
      (∀ j, (T.tent j).ValidCut (d j)) →
      (∀ j, Covered p.val c (T.tent j) (Y j) (B j)) →
      ∀ᶠ z : ℝ in atTop, ∀ r (P : Probe.Column K),
        Costs (Probe.series Z) (fun _ : Unit => localOnTask i V (S ++ T) s z (c/z) r p P)
          (fun j u => point i V (S ++ { T with tent := Y }) z j u.2) (2 * (a:ℝ)) := by
  intro s p c cp a ha S A T κ inst B Y _ contains keep tagged _ cv
  let v : FinPlace ℚ := ⟨p.val, fun x => ⟨x, Rat.cast_id _⟩⟩
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  let D : LocalData v.whole K v.resPrime.val := ⟨c,cp,i.comp v.whole.subtype⟩
  obtain ⟨X,U,e,path,tags⟩ := tagged v rfl
  let : Finite X := path.finite
  obtain ⟨q⟩ := Bose.Net.prepare D U T Y B (fun j k => (tags ⟨j,k⟩).2) cv
  have pos : 0 < (a:ℝ) := by exact_mod_cast ha
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (q.account / (a:ℝ))] with t ht ready
  intro r P
  let b := P.localAt s (D.c/t) p
  have align : b.val.resPrime = v.resPrime := rfl
  have hp : 0 < D.c / t := div_pos D.pos ht
  have hb : b.At (D.c/t) := P.localAt_ok s _ p hp
  let hot := Probe.varying Z (Probe.iso K) b hp hb
  let cold := TrivialFamily.along Z Prod.snd (Probe.forget Z)
  have hotCal : hot.Calibrated := rfl
  have coldCal : cold.Calibrated := rfl
  have h := Source.scalar i b.val align D rfl ht
  have hc := trivAV_ultra K
  have cover : hot.Covers cold 0 := Probe.covers_column Z (Probe.iso K) b hp hb
  let F := (hot.readout D.φ t h.ultra (L:=L))
  have lo : Lower F t := finite_lower hot D.φ h.ultra hotCal h.integral ht L
  have back : Returns Z i (cold.readout D.φ t hc (L:=L)) Prod.snd (Probe.forget Z) t :=
    TrivialFamily.returns Z Prod.snd (Probe.forget Z) i v t L
  have old := Probe.start_onTask Z i V (S ++ T) v s p t (D.c/t) r hp P
  have fixed : ∀ j : (S ++ T).I, (A ++ T).Has ((S ++ T).z j) ((S ++ T).tent j) := by
    rintro (j|j)
    · exact (contains j).inl _
    · exact (T.has j).inr _
  have add := enter F V ((S ++ T).map v.toWhole) ((A ++ T).map v.toWhole) lo
    (finite_free hot D.φ h.ultra hotCal h.integral ht L) (fun j => (fixed j).map v.toWhole) old
  have mid := Bose.Net.middle D U T Y Z i Prod.snd (Probe.forget Z) q
    hot cold hotCal coldCal h hc cover back pos ready
  let rate := fun (_ : Unit) u => localOnTask i V (S ++ T) s t (c/t) r p P u
  have cmp := path_balance Z i V A T v t {T with tent := Y}
    Prod.snd (Probe.forget Z) F U (A:=showRows (Probe.series Z) rate) path ht lo
    (upper Z (i.comp v.whole.subtype) t ht L) add mid
  rw [← two_mul] at cmp
  let R := {T with tent := Y}
  have back' : Costs (plus Z) (point i V (A ++ R) t) (point i V (S ++ R) t) 0 := by
    apply point_mono Z i V ht
    rintro (j|j)
    · exact Or.inr (keep j)
    · exact Or.inr ⟨_,(R.has j).inr _,fun _ => le_max_left ..⟩
  have done := (toCosts.mp cmp).trans ((costs_pull Prod.snd (Probe.forget Z)).mpr back')
  rwa [add_zero] at done

theorem direct_onTask (V : View Plane L) :
  ∀ (s : Finset Nat.Primes) (p : s) {c : ℝ}, 0 < c →
    ∀ {a : ℚ}, 0 < a →
    ∀ (S T : Sensors (𝓞 ℚ) L) {κ : T.I → Type} [∀ j, Finite (κ j)]
      (B : ∀ j, κ j → TagRequest)
      (Y : T.I → Tent) (d : T.I → ℝ),
      (∀ v : FinPlace ℚ, v.resPrime = p.val → Requests V S v T.z B a) →
      (∀ j, (T.tent j).ValidCut (d j)) →
      (∀ j, Covered p.val c (T.tent j) (Y j) (B j)) →
      ∀ᶠ z : ℝ in atTop, ∀ r (P : Probe.Column K),
        Costs (Probe.series Z) (fun _ : Unit => localOnTask i V (S ++ T) s z (c/z) r p P)
          (fun j u => point i V (S ++ { T with tent := Y }) z j u.2) (2 * (a:ℝ)) := by
  intro s p c cp a ha S T κ inst B Y d
  exact direct_background Z i V s p cp ha S S T B Y d S.has
    (fun j => ⟨_,(S.has j).inl _,fun _ => le_max_left ..⟩)

theorem direct_with_base (V : View Plane L) :
  ∀ (s : Finset Nat.Primes) (p : s) {c : ℝ}, 0 < c →
    ∀ {a : ℚ}, 0 < a →
    ∀ (S A T : Sensors (𝓞 ℚ) L) {κ : T.I → Type} [∀ j, Finite (κ j)]
      (B : ∀ j, κ j → TagRequest)
      (Y : T.I → Tent) (d : T.I → ℝ),
      (∀ j, ∃ W, (S ++ {T with tent := Y}).Has (A.z j) W ∧
          ∀ x, (A.tent j).W x ≤ max (W.W x) 0) →
      (∀ v : FinPlace ℚ, v.resPrime = p.val → Requests V (S ++ A) v T.z B a) →
      (∀ j, (T.tent j).ValidCut (d j)) →
      (∀ j, Covered p.val c (T.tent j) (Y j) (B j)) →
      ∀ᶠ z : ℝ in atTop, ∀ r (P : Probe.Column K),
        Costs (Probe.series Z) (fun _ : Unit => localOnTask i V (S ++ T) s z (c/z) r p P)
          (fun j u => point i V (S ++ { T with tent := Y }) z j u.2) (2 * (a:ℝ)) := by
  intro s p c cp a ha S A T κ inst B Y d keep
  apply direct_background Z i V s p cp ha S (S ++ A) T B Y d (fun j => (S.has j).inl A)
  rintro (j|j)
  · exact ⟨_,(S.has j).inl _,fun _ => le_max_left ..⟩
  · exact keep j

end RampTags
end
