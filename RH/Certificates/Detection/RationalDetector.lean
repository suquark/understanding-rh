-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Sheet.CertifiedStage

/-! If a finite rational observation survives on arbitrarily late
tables, it survives on each fixed real page, with no change to the
observation. The correction is applied to both sets of inequalities
simultaneously. This does not require an effective convergence rate. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
open Issue Algebraic
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}

open scoped Classical
theorem survives (t : Test Reading) (r : Batch Z)
    (h : ∃ᶠ n in atTop, exclude t (prefixAt n) ≠ true) :
    ∃ v, Algebraic.Exact r (response v) ∧ holdsAt w t (response v) := by
  let u := (pages r).both (t.rename (decode w))
  let x := u.protect globalKey
  have near : ∀ δ : ℝ, 0 < δ → ∃ v, x.holds δ v := by
    intro δ hd
    obtain ⟨m,large,hm⟩ := ((eventually_ge_atTop (levelOf t)).and (all_at w r hd)).exists
    obtain ⟨n,bad,enough⟩ := (h.and_eventually hm).exists
    rw [ne_eq,exclude_iff w] at bad
    push Not at bad
    obtain ⟨y,h₀,ok⟩ := bad
    refine ⟨read (rounded m y),Test.allow globalKey ⟨(enough y h₀).1,
      Test.mono _ _ (unchanged w m y t (large.trans (Nat.le_succ _)) ok) hd.le⟩ hd.le ?_⟩
    rintro (a|b) ha
    · change 0 ≤ (Amount.zero.larger _).val
      rw [Amount.val_larger,Amount.val_zero]
      exact le_max_left ..
    · cases ha
  obtain ⟨v,_,hv⟩ := Test.finds x near
  have ok : u.holds 0 (columns (response v)) := by
    rw [read_clip]
    exact Test.accept globalKey hv
  obtain ⟨a,b⟩ := (pages_ok ..).mp ok.1
  refine ⟨v,⟨?_,a,b⟩,ok.2⟩
  intro j
  exact div_nonneg (le_max_left _ _) (log_nonneg (by norm_num))

theorem detected (t : Test Reading)
    (h : ∀ᶠ u in plus Z, ¬holdsAt w t u) :
    ∀ᶠ n in atTop, exclude t (prefixAt n) = true := by
  by_contra bad
  have l : ∃ᶠ n in atTop, exclude t (prefixAt n) ≠ true := by
    simpa only [Filter.Frequently,ne_eq,not_not] using bad
  obtain ⟨r,hr⟩ := ((above_plus Z).mp h).exists
  obtain ⟨v,hv,yes⟩ := survives w t r l
  exact hr v hv yes

theorem sufficient {t : Test Reading} {n : GroundInput} (e : exclude t n = true) (Z : Kit K) :
    ∀ᶠ u in plus Z, ¬holdsAt w t u := by
  apply (above_plus Z).mpr
  filter_upwards [Certificate.on_sheet w Z n] with q ok y hy
  exact (exclude_iff w t n).mp e y (ok y hy)

theorem stopping (t : Test Reading) (Z : Kit K) :
    (∃ n, exclude t n = true) ↔ ∀ᶠ u in plus Z, ¬holdsAt w t u :=
  ⟨fun ⟨_,e⟩ => sufficient w e Z,fun h => let ⟨n,b⟩ := (detected w t h).exists; ⟨prefixAt n,b⟩⟩

include w in
theorem feasible [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (n : GroundInput) :
    exclude .yes n ≠ true := by
  obtain ⟨_,h⟩ := Certificate.passed w seed funded n
  exact fun bad => (exclude_iff w .yes n).mp bad _ (Certificate.confirmed w h) trivial

include w in
theorem populated [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) :
    (plus Z).NeBot := by
  refine ⟨fun bad => ?_⟩
  have absent : ∀ᶠ u in plus Z, ¬holdsAt w .yes u := by rw [bad]; simp
  obtain ⟨n,e⟩ := (stopping w .yes Z).mpr absent
  exact feasible w seed funded n e

end ExactPrice.RationalOnly
end
