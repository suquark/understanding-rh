module
public import RH.Coefficients.Weights.FireShift
public import RH.Coefficients.Wires.FireExtra
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

attribute [local implicit_reducible] addRows addTaps shift
variable {I J : Type} [Fintype Y]
private lemma heat_shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]

lemma fire_increment [Finite L] [Finite X] [Finite I] [Finite J]
    (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).fire P j₀ t w + (model r a A).fire P j₀ t 1 ≤
      T.fire P j₀ t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).fire P j₀ t 1 := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← fire_add_model P j₀ hnv, ← fire_add_model P j₀ hnv]
  change final.fire P j₀ t u ≤ start.fire P j₀ t u
  -- Step 1: shift
  have h₁ : shifted.fire P j₀ t u ≤ start.fire P j₀ t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact fire_shift P j₀ hnv hj₀ start z ht (fun y => e.taps (hr y)) w
  -- Step 2: restore homogeneous A taps
  have h₂ : reset.fire P j₀ t u ≤ shifted.fire P j₀ t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← heat_shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine fire_id P j₀ hnv hj₀ ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  -- Step 3: face at zero in B taps
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine fire_face P j₀ t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_ u u (fun l => .rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (plainSeries j₀ l (linear c)) (plainSeries j₀ l (linear c)) :=
    plain_face_lin j₀ l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · simpa using! plain_face_rename j₀ l h (T.tap i)
  · change IsFace wt 0 (plainSeries j₀ l (linear (B j) + old (B j))) (plainSeries j₀ l (old (B j)))
    have hf : IsFace wt 0 (plainSeries j₀ l (old (B j))) (plainSeries j₀ l (old (B j))) :=
      plain_face_rename j₀ l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · simpa using! hl (A i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
