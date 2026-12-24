-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalReturn

/-! A stopping test. Add a proposed closed condition to the finite
system before solving. Rejection is a numerical check, independent
of real sites and of the interpretation of the coefficient field. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Issue Algebraic
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}

namespace Certificate

/-- The equality test compares rational descriptions. A rational copy in
the complex numbers is used only in the proof that this is an equivalence. -/
def same : Setoid Reading where
  r i j := equal i j = true
  iseqv := by
    let w := (algebraMap ℚ ℂ).rangeRestrictFieldEquiv
    let _ := NumberField.of_ringEquiv ℚ _ w
    have h := equal_iff w
    exact ⟨fun i => (h i i).mpr rfl,fun e => (h _ _).mpr ((h _ _).mp e).symm,
      fun e f => (h _ _).mpr (((h _ _).mp e).trans ((h _ _).mp f))⟩

def Column := Quotient same
def name (i : Reading) : Column := Quotient.mk same i
instance : DecidableEq Column :=
  @Quotient.decidableEq _ same fun x y => inferInstanceAs (Decidable (equal x y = true))

noncomputable def label : Column → Algebraic.Key K :=
  Quotient.lift (s := same) (decode w) fun _ _ h => (equal_iff w _ _).mp h

theorem label_injective : Function.Injective (label w) := by
  intro a b
  refine Quotient.inductionOn₂ (s₁ := same) (s₂ := same) a b fun i j h => ?_
  exact Quotient.sound ((equal_iff w i j).mpr h)

end Certificate

def exclude (t : Test Reading) (n : GroundInput) : Bool :=
  ((((sheet (requests n) n.arithmetic).both t).protect globalBit).rename Certificate.name).reject

open PriceDescent.Named.Joint (coordinateLevel retained)

def entryLevel : Reading → ℕ
  | .inl a => Finset.univ.sup (coordinateLevel ∘ a.site)
  | .inr _ => 0

def levelOf (t : Test Reading) : ℕ :=
  (t.vars.map entryLevel).toFinset.sup id

noncomputable section
open scoped Classical

def holdsAt (t : Test Reading) (u : Unified.Row K) : Prop :=
  (t.rename (decode w)).holds 0 (columns u)

theorem read_clip (y : Readings K) :
    columns (response y) = Test.clip globalKey (read y) := by
  funext i
  rcases i with a|⟨d,v,a⟩
  · change max 0 (read y (.inl a)) / log 2 * log 2 = max 0 (read y (.inl a))
    rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  · rfl

theorem exclude_iff (t : Test Reading) (n : GroundInput) :
    exclude t n = true ↔ ∀ y, fits w n y → ¬ holdsAt w t (response y) := by
  let q := (sheet (requests n) n.arithmetic).both t
  let x := (q.rename (decode w)).protect globalKey
  have iden : exclude t n = x.reject := by
    rw [exclude,Test.reject_on _ _ _ (Certificate.label_injective w)]
    change ((q.protect globalBit).rename (decode w)).reject = _
    rw [tagging]
  rw [iden]
  constructor
  · intro h y hy yes
    refine (Test.reject_iff _).mp h (columns (response y))
      (Test.allow globalKey ⟨hy,yes⟩ le_rfl ?_)
    rintro (a|b) ok
    · rw [read_clip]
      exact le_max_left ..
    · cases ok
  · intro h
    by_contra bad
    let y := x.output
    have sat : (q.rename (decode w)).holds 0 (columns (response y)) := by
      rw [read_clip]
      exact Test.accept globalKey (Test.read_failed bad)
    exact h y sat.1 sat.2

lemma unchanged (m : ℕ) (y : Readings K) (t : Test Reading) (enough : levelOf t ≤ m+1)
    (ok : holdsAt w t (response y)) :
    (t.rename (decode w)).holds 0 (read (rounded m y)) := by
  rw [Test.rename_ok]
  unfold holdsAt at ok
  rw [Test.rename_ok] at ok
  refine (t.congr 0 ?_).mp ok
  rintro (a|⟨d,v,x⟩) ha
  · change (response y).H (RationalRead.seen w a) =
      (read (rounded m y) ∘ H) (RationalRead.seen w a)
    have h : entryLevel (.inl a) ≤ m + 1 :=
      (Finset.le_sup (f:=id) (List.mem_toFinset.mpr (List.mem_map_of_mem ha))).trans enough
    have eq : site m ∘ (Survey.site ∘ a.site) = Survey.site ∘ a.site := by
      funext i
      exact retained ((Finset.le_sup (f:=coordinateLevel ∘ a.site) (Finset.mem_univ i)).trans h)
    have asMap : RationalRead.seen w a =
        Obj.map (Survey.site ∘ a.site) (Raw.of a.base (a.tensor w)).obj :=
      RationalRead.RawMove.relocate_eq w a a.site
    rw [row_at,Function.comp_apply,asMap,Obj.map_map,eq]
  · rfl
end

end ExactPrice.RationalOnly
end
