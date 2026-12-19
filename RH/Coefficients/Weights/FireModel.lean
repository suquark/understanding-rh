module
public import RH.Coefficients.Weights.FireMove
public import RH.Coefficients.Wires.FireBase
public import RH.Coefficients.Weights.FireIncrement
public import RH.Coefficients.Masks.ProofModel
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R L X Y I J : Type} [CommRing R]

/-- The data used by the finite comparisons. There is no price on all objects. -/
structure Cook (R : Type) [CommRing R] (K : Type) [Field K] {Ω : Type*}
    (G : Filter Ω) (v₀ : AbsoluteValue K ℝ) where
  P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)
  j : R →+* K
  hnv : IsNonarchimedean v₀
  hj : ∀ x, v₀ (j x) ≤ 1
  t : ℝ
  ht : 0 < t

namespace Cook

variable (S : Cook R K G v₀)

section
variable [Finite L] [Finite X] [Finite Y]
  {T : Bose R L X} {U : Bose R L Y}

lemma mono {f : X → Y} (h : T.Embeds U f) :
    T.fire S.P S.j S.t 1 ≤ U.fire S.P S.j S.t 1 :=
  fire_plain_mono S.P S.j S.hnv S.hj S.ht h

lemma same {U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.fire S.P S.j S.t w ≤ U.fire S.P S.j S.t w :=
  fire_id S.P S.j S.hnv S.hj S.ht h w

lemma identify (e : X ≃ Y)
    (h : ∀ {W : Type} [Finite W] (V : Bose R L W) (f : Y → W), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.fire S.P S.j S.t 1 = U.fire S.P S.j S.t 1 := by
  refine le_antisymm (S.mono ((h U id Function.injective_id).mpr (.refl _))) ?_
  exact S.mono ((h T e.symm e.symm.injective).mp (by simpa using Embeds.refl T))

lemma free [Finite J] {b : J → Pair} {z : J → Signal R L X}
    (hz : ∀ j, T.Taps (z j) (b j)) :
    (T.addTaps b z).fire S.P S.j S.t 1 = T.fire S.P S.j S.t 1 := by
  refine le_antisymm (S.mono (f:=id) ?_) (S.mono (T.embeds_addTaps b z))
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j

end

variable [Fintype Y] [Finite I] [Finite J] (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

def cost (S : Cook R K G v₀) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Panel G :=
  (model r a A).fire S.P S.j S.t 1

section
variable {r a A}

lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.mono (embeds_id le_rfl rfl h)

lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)

end

lemma plain_addRows [Finite L] [Finite X] (T : Bose R L X) (r : Y → Pair) :
    (T.addRows r).fire S.P S.j S.t 1 = T.fire S.P S.j S.t 1 := by
  simpa using fire_addRows S.P S.j S.hnv S.hj S.t T r 1 S.ht

lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := fire_add_model S.P S.j S.hnv S.t T r a A 1
  rw [map_one,S.free (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.plain_addRows,
    fire_empty S.P S.j S.hnv S.hj S.ht,zero_add] at e
  exact e.symm

lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim

lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim

/-- Model increment principle, written with an amalgamated tap family. -/
lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) (w : BoseWeight K L X := 1) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).fire S.P S.j S.t w + S.cost r a A ≤
      T.fire S.P S.j S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact fire_increment S.P S.j S.hnv S.hj S.ht T r a b A B z hr ha w

/-- The model cost for a single row with all tapped forms equal
to that row coordinate. -/
def scalar (c : Pair) (a : I → Pair) : Panel G :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)

lemma scalar_nonneg (c : Pair) (a : I → Pair) : 0 ≤ S.scalar c a :=
  S.cost_nonneg _ _ _

lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()

lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) (w : BoseWeight K L X := 1) :
    (T.addTaps b (fun _ => z)).fire S.P S.j S.t w + S.scalar c a ≤
      T.fire S.P S.j S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) (fun _ => hc) (by simpa using ha) w
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h

/-- Diagonal models factor into one-row models. -/
lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases isEmpty_or_nonempty Y with
    | inl _ => rw [S.cost_empty, Fintype.sum_empty]
    | inr hY =>
      obtain ⟨y⟩ := hY
      let Z := {z // z ≠ y}
      have hlt : Nat.card Z < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hy => hy rfl
      -- Peel off the row y. By induction it suffices to add this
      -- one row as a separate model.
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
        ← ih _ hlt (fun z : Z => r z) (fun z => d z) rfl, add_comm]
      symm
      unfold scalar cost
      rw [← fire_add_model S.P S.j S.hnv S.t, map_one]
      let e : Z ⊕ Unit ≃ Y :=
        (Equiv.optionEquivSumPUnit Z).symm.trans (Equiv.optionSubtypeNe y)
      apply S.identify e
      intro X _ V f hf
      rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
        model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
        model_embeds_iff _ _ _ hf]
      simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
        e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
      rw [and_assoc]
      exact and_and_and_comm

end Cook
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

end
