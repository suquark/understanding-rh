module
public import RH.Coefficients.Wires.FireMono
public import RH.Coefficients.Wires.FireProduct
public import RH.Coefficients.Wires.FireBase
public import RH.Coefficients.Weights.FireAffine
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

attribute [local implicit_reducible] addRows addTaps model
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) (t : ℝ)
section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)

open scoped Classical in
private lemma hot_entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).hotEntry j₀ (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.hotEntry j₀ w l d * j₀ (if n = 0 then 1 else 0) := by
  simp only [hotEntry, splitRows_symm, powers_addRows, plainSeries_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * plainSeries j₀ l (T.powers d.2)) 1

include hnv hj₀ in
lemma fire_addRows [Finite L] (ht : 0 < t) :
    (T.addRows r).fire P j₀ t (BoseWeight.rename Sum.inl w) = T.fire P j₀ t w := by
  classical
  refine le_antisymm ?_ (fire_mono P j₀ hnv hj₀ ht (T.embeds_addRows r) w)
  -- Reverse: discard positive degrees in new rows.
  refine fire_le_pull P j₀ hnv hj₀ t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [hot_entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]

end

include hnv hj₀
theorem fire_id [Finite L] [Finite X] {t : ℝ} (ht : 0 < t)
    {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.fire P j₀ t w ≤ U.fire P j₀ t w := by simpa using fire_mono P j₀ hnv hj₀ ht h w

theorem fire_plain_mono [Finite L] [Finite X] [Finite Y] {t : ℝ} (ht : 0 < t)
    {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (h : T.Embeds U f) :
    T.fire P j₀ t 1 ≤ U.fire P j₀ t 1 := by simpa using fire_mono P j₀ hnv hj₀ ht h 1

theorem fire_empty {t : ℝ} (ht : 0 < t) :
    (empty R (⊥ : View Plane Unit)).fire P j₀ t 1 = 0 := by
  refine le_antisymm ?_ (fire_nonneg P j₀ _)
  let p : Pair := ⟨0,-1⟩
  have h : (empty R (⊥ : View Plane Unit)).Embeds
      (model (fun _ : Unit => 0) (fun _ : Unit => p) (fun _ _ => (1 : R))) Empty.elim :=
    ⟨fun x => x.elim,le_rfl,fun x => x.elim,fun i => i.elim⟩
  have e := fire_plain_mono P j₀ hnv hj₀ ht h
  rw [fire_model_wire P j₀ hnv ht 0 p (by simp [p])] at e
  simpa [p] using e

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
