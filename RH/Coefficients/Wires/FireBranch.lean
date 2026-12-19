module
public import RH.Coefficients.Wires.FireGrid
public import RH.Coefficients.Grading.SectorFamilyTransform
import all RH.Coefficients.Sectors.Kernel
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
variable [Finite L] [Finite X] [Finite Y]
  (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) (t : ℝ)
  (T : Bose R L X) (U : Bose R L Y)
  (w : BoseWeight K L X) (v : BoseWeight K L Y)

open Function
include hnv hj₀

/-- Branching rule for pressure comparison. To produce target entries
(sum over branches indexed by `J`), each branch requests one source degree.
Require that the branch can be recovered (`pick`) and each site can check
its own degree coordinates (`hreq`); also allow local multipliers depending
on the label, target degree, and branch.

These are conditions on single-copy coefficients; sector estimates handle
the sums on arbitrary powers. -/
lemma fire_le_branch {J : Type}
    (req : Deg Y U.I → J → Deg X T.I) (pick : Deg X T.I → J)
    (m : L → Deg Y U.I → J → R)
    (hl : U.label.center ≤ T.label.center)
    (hi : ∀ e j, pick (req e j) = j)
    (hreq : T.seat.comap (fun p => req p.2 (pick p.1)) ≤ T.seat.prod U.seat)
    (hm : (T.label.center.prod (T.seat.prod U.seat)).Pure (fun z =>
      m z.1 z.2.2 (pick z.2.1)))
    (hfin : ∀ l e, (support fun j => T.hotEntry j₀ w l (req e j) * j₀ (m l e j)).Finite)
    (hc : ∀ l e, U.hotEntry j₀ v l e = ∑ᶠ j, T.hotEntry j₀ w l (req e j) * j₀ (m l e j))
    (hs : ∀ l e j, T.hotEntry j₀ w l (req e j) * j₀ (m l e j) ≠ 0 →
      U.score t e ≤ T.score t (req e j)) :
    U.fire P j₀ t v ≤ T.fire P j₀ t w := by
  classical
  -- Write the branch formula as a degree kernel.
  let k (l : L) (d : Deg X T.I) (e : Deg Y U.I) :=
    (if req e (pick d) = d then 1 else 0) * m l e (pick d)
  let g l e d := T.hotEntry j₀ w l d * j₀ (k l d e)
  let f l e j := T.hotEntry j₀ w l (req e j) * j₀ (m l e j)
  have hg l e j : g l e (req e j) = f l e j := by simp [g, k, hi, f]
  have hp l e d (hd : g l e d ≠ 0) : req e (pick d) = d := by
    by_contra h
    simp [g, k, h] at hd
  have bij l e : Set.BijOn (req e) (support (f l e)) (support (g l e)) := by
    refine ⟨fun j h => ?_, (LeftInverse.injective (hi e)).injOn, fun d h => ?_⟩
    · simpa only [mem_support, hg] using h
    · have r := hp l e d h
      exact ⟨pick d, by rwa [mem_support, ← hg, r], r⟩
  rw [← T.hotGrid_fire, ← U.hotGrid_fire, ← add_zero (P.graded (T.hotGrid j₀ t w)),
    ← Panel.value_zero]
  refine P.graded_transform hnv (Graded.simple _ _ j₀ hj₀ k hl ?_ ?_ ?_ ?_)
  · have sep : T.seat.Separates := (T.graded 0 1).degreeView_separates
    refine View.Pure.mul ?_ hm
    refine View.pure_eq sep ?_ ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
  · intro l e
    change (support (g l e)).Finite
    rw [← (bij l e).image_eq]
    exact (hfin l e).image _
  · intro l e
    change U.hotEntry j₀ v l e = ∑ᶠ d, g l e d
    refine (hc l e).trans (show (∑ᶠ j, f l e j) = _ from ?_)
    rw [← finsum_mem_support (f l e), ← finsum_mem_support (g l e)]
    exact finsum_mem_eq_of_bijOn _ (bij l e) fun _ _ => (hg _ _ _).symm
  · intro l d e h
    obtain ⟨j, hj, rfl⟩ := (bij l e).surjOn h
    rw [add_zero]
    exact hs l e j hj

/-- Deterministic request with local multipliers. -/
lemma fire_le_pull (req : Deg Y U.I → Deg X T.I) (m : L → Deg Y U.I → R)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hm : (T.label.center.prod U.seat).Pure (fun z => m z.1 z.2))
    (hc : ∀ l e, U.hotEntry j₀ v l e = T.hotEntry j₀ w l (req e) * j₀ (m l e))
    (hs : ∀ l e, T.hotEntry j₀ w l (req e) * j₀ (m l e) ≠ 0 →
      U.score t e ≤ T.score t (req e)) :
    U.fire P j₀ t v ≤ T.fire P j₀ t w := by
  refine fire_le_branch P j₀ hnv hj₀ t T U w v (fun e _ => req e) (fun _ => ())
    (fun l e _ => m l e) hl (fun _ _ => rfl) (fun _ _ _ h => hreq h.2) ?_
    (fun _ _ => Set.toFinite _) (fun l e => ?_) (fun l e _ => hs l e)
  · exact hm.pull (W := T.label.center.prod (T.seat.prod U.seat))
      (f := fun z => (z.1, z.2.2)) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
  · simpa [finsum_eq_sum_of_fintype] using hc l e

/-- Deterministic request without multipliers. -/
lemma fire_le_copy (req : Deg Y U.I → Deg X T.I)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hc : ∀ l e, U.hotEntry j₀ v l e = T.hotEntry j₀ w l (req e))
    (hs : ∀ l e, T.hotEntry j₀ w l (req e) ≠ 0 → U.score t e ≤ T.score t (req e)) :
    U.fire P j₀ t v ≤ T.fire P j₀ t w := by
  refine fire_le_pull P j₀ hnv hj₀ t T U w v req (fun _ _ => 1) hl hreq (View.pure_const ..) ?_ ?_
  · simpa using hc
  · simpa using hs

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
