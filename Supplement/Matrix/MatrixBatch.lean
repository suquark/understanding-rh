module
public import Supplement.Matrix.MatrixMaps
public import RH.Prices.Program.H17Cover
public import RH.Prices.Supply.Driver
import Mathlib.Tactic.Linarith
/-! Simultaneous finite requests, with the original batch of tests
retained. The realised batch uses the same rules as the ordinary proof. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open ExactPrice Algebraic
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]

theorem available (r : Batch (ShortFit.allowedKit K)) : ∃ u, Algebraic.Exact r u := by
  obtain ⟨v,_,hv⟩ := Test.finds ((pages r).protect globalKey)
    (prepared Derivation.initial Depth.cover r (t:=pages r) (fun _ _ => Iff.rfl))
  have ok : (pages r).holds 0 (columns (response v)) := by
    rw [RationalOnly.read_clip]
    exact Test.accept globalKey hv
  exact ⟨response v,fun _ => div_nonneg (le_max_left ..) (log_nonneg (by norm_num)),
    (pages_ok ..).mp ok⟩

/-- Arbitrary finite lists, unrelated task targets, also allowing x = y. -/
theorem batch {J : Type*} [Finite J] (base : Batch (ShortFit.allowedKit K))
    (d : J → Unified.Task K) (p : ∀ j, ↥(d j).primes) (x y : J → Grid)
    (I : J → Type) [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)] [∀ j, DecidableEq (I j)]
    (A U V U' V' : ∀ j, Matrix (I j) (I j) ℤ)
    (s : ∀ j, I j → ℕ) (hs : ∀ j i, s j i ≠ 0)
    (f : ∀ j, U j * A j * V j = form (s j)) (g : ∀ j, U' j * form (s j) * V' j = A j)
    (ε : J → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ r : Batch (ShortFit.allowedKit K), base ≤ r ∧ ∀ q, r ≤ q →
      (∃ u, Algebraic.Exact q u) ∧ ∀ u, Algebraic.Exact q u → ∀ j,
        let prime := (p j).val.resPrime.val
        let D := dist (Survey.site (x j)) (Survey.site (y j))
        let t := ((d j).rate:ℝ)
        let P := price (d j) (p j) (x j) (y j) (A j) u
        if D = 0 then P = -(t * log prime *
          Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat prime (s j i)))
        else |P - D * log (∑ i, (prime:ℝ) ^ (-(t * padicValNat prime (s j i))/D))| < ε j := by
  let Z := ShortFit.allowedKit K
  have req : ∀ᶠ u in demand Z, ∀ j,
        let prime := (p j).val.resPrime.val
        let D := dist (Survey.site (x j)) (Survey.site (y j))
        let t := ((d j).rate:ℝ)
        let P := price (d j) (p j) (x j) (y j) (A j) u
        if D = 0 then P = -(t * log prime *
          Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat prime (s j i)))
        else |P - D * log (∑ i, (prime:ℝ) ^ (-(t * padicValNat prime (s j i))/D))| < ε j := by
    apply eventually_all.mpr
    intro j
    by_cases h : dist (Survey.site (x j)) (Survey.site (y j)) = 0
    · have same : x j = y j := by
        funext i
        have e : (x j i:ℝ) = (y j i:ℝ) :=
          congrArg (fun z : Plane => z i) (dist_eq_zero.mp h)
        exact_mod_cast e
      filter_upwards [matrix_point Z (d j) (p j) (x j) (A j) (s j) (hs j) _ _ _ _ (f j) (g j)]
        with u law
      dsimp only
      rwa [ite_eq_left h,←same]
    have pos := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    filter_upwards [matrix_price Z (d j) (p j) (x j) (y j) (A j) (s j) (hs j) _ _ _ _
      (f j) (g j) pos (he j)] with u law
    dsimp only
    rw [ite_eq_right h]
    rwa [phi_eq _ (p j).val.resPrime.property.pos] at law
  obtain ⟨r,h⟩ := eventually_atTop.1 ((above Z).mp req)
  exact ⟨base ⊔ r,le_sup_left,fun q hq =>
    ⟨available q,h q (le_trans le_sup_right hq)⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
