import RH.Analysis.PrimeCounts.PrimeBound

/-! A uniform analytic cost for cutting a translated prime sum to the entire range
of the binary log window. Only the full prime series and elementary estimates
for its window occur here. There is no choice of a dilation or a prime set. -/

noncomputable section
open Filter Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open private Disk.primeScaledTail from RH.Analysis.PrimeCounts.PrimeBound

namespace Disk.Binary

/-- With δ = 1/(4J+200), take g = δ/6 so that 12gT = log b.
Once T exceeds α, one profile works at all translations.
The last inequality restores the whole series with a loss of at most 1/m. -/
theorem smooth_window {J b k : ℕ} {α c : ℝ}
    (hb : 1 < b) (hc : 0 ≤ c) (hc' : c ≤ 1) (hα : 36 ≤ α * (primeDelta J)^2)
    (onset : α ≤ log (Xval b (b^J)))
    (hk : |(k:ℝ)-α*log (Xval b (b^J))| ≤ log (Xval b (b^J))) :
    let T := log (Xval b (b^J))
    let W := profile α T c k
    Antitone (left α T k) ∧
    (∀ x, left α T k x ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ u : ℝ, 0 ≤ u → primeSum α c u k ≤
        (∑' p : Nat.Primes, dLog p *
          (if -log b < log p.val-T+u ∧ log p.val-T+u ≤ log b then W (log p.val-T+u) else 0)) +
            1 / ((b^J:ℕ):ℝ) := by
  intro T W
  have ha : 0 < α := by
    by_contra! neg
    linarith [mul_nonpos_of_nonpos_of_nonneg neg (sq_nonneg (primeDelta J))]
  have hT : 0 < T := ha.trans_le onset
  let g := primeDelta J / 6
  have hg : 0 < g := by unfold g primeDelta; positivity
  have hg' : g ≤ 1/16 := by
    unfold g primeDelta
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) J]
  have budget : 1 ≤ α*g^2 := by unfold g; linarith
  have width : 12*g*T = log b := by
    unfold T g primeDelta
    rw [primeLog J hb]
    field_simp
    ring
  refine ⟨anti ha T k,fun x => ?_,?_⟩
  · unfold left
    exact ⟨cut_nn (by positivity) _,cut_le (by positivity) _⟩
  intro u hu
  have cut := (primeTail width hg hg' ha hT hu hc hc' onset hk budget).2
  exact cut.trans (add_le_add le_rfl (Disk.primeScaledTail (pow_pos (by omega) J) hb))

end Disk.Binary
