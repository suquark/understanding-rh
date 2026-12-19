module
public import RH.Coefficients.Wires.FireMono
public import RH.Coefficients.Weights.FireTable
import all RH.Coefficients.Bose.ShiftCost
import all RH.Coefficients.Bose.Substitute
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

open Slices
attribute [local implicit_reducible] shift addTaps
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1)
  (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)

include hnv hj₀
theorem fire_shift [Finite L] [Finite X] [Finite Y]
    {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) : (T.shift z).fire P j₀ t (BoseWeight.rename Sum.inl w) ≤ T.fire P j₀ t (BoseWeight.rename Sum.inl w) := by
  -- Freely add taps for the shifts.
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  have e := fire_mono P j₀ hnv hj₀ ht hu (BoseWeight.rename Sum.inl w)
  rw [BoseWeight.rename_id] at e
  refine le_trans ?_ e
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.hotEntry j₀ (BoseWeight.rename Sum.inl w) l (req e j) * j₀ (m e j)
  -- Single-copy coefficient identity.
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      (Function.support (branch l e)).Finite ∧
        (T.shift z).hotEntry j₀ (BoseWeight.rename Sum.inl w) l e = ∑ᶠ j, branch l e j := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    have hh := weighted_shift_table j₀ z l (T.powers d.2) w d.1 k
    simp only [branch, hotEntry, shift_powers, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk,
      add_zero, splitTaps_symm]
    simpa only [extra, U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, plainSeries_rename,mul_assoc] using hh
  refine fire_le_branch P j₀ hnv hj₀ t U (T.shift z) _ _ req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ (fun l e => (he l e).1) (fun l e => (he l e).2) ?_
  · -- Locality of requests
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  · -- Multiplier splits over Y rows
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  · -- Extra tap and row scores cancel
    intro l e j _
    simp only [U, req, score_addTaps, map_add, shift_score, neg_div, neg_add_cancel_right]
    exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
