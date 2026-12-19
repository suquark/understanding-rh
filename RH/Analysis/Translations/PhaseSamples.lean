import RH.Analysis.Translations.PhaseBands

/-! Choose a logarithmic dilation at each arithmetic scale. All the permitted
intervals are placed after the phase is specified. -/
noncomputable section
open Filter Topology Asymptotics Real
open ResidueGrowth.Ordinary
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

private def phaseWidth (A : ℕ) : ℝ := 4/(A:ℝ)

private theorem phaseWidth_limit : Tendsto phaseWidth atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The last possible log coordinate for a progression with period D,
starting at or after sqrt(T), divided by T. -/
private theorem phase_limit {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) (D : ℝ) :
    Tendsto (fun A => (√(T A)+(phaseWidth A*T A+2)*D)/T A) atTop (𝓝 0) := by
  have hs : Tendsto (fun A => 1/√(T A)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp ht)
  have h2 : Tendsto (fun A => 2/T A) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hl : Tendsto (fun A => 1/√(T A)+(phaseWidth A+2/T A)*D) atTop (𝓝 0) := by
    simpa using hs.add ((phaseWidth_limit.add h2).mul_const D)
  apply hl.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with A hp
  have hx : √(T A)/T A = 1/√(T A) := by
    have hsp := sqrt_pos.mpr hp
    rw [div_eq_div_iff hp.ne' hsp.ne',one_mul,←sq,sq_sqrt hp.le]
  rw [add_div,hx]
  field_simp

private lemma mlog {J b : ℕ} (hJ : 1 ≤ J) (hb : 1 < b) (hl : 1 ≤ log b) :
    1 ≤ log (↑(b^J:ℕ):ℝ) ∧ log (↑(b^J:ℕ):ℝ) ≤ log (Xval b (b^J)) := by
  rw [Nat.cast_pow,log_pow,primeLog J hb]
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  constructor <;> nlinarith

/-- For an arbitrary phase at each scale, choose a sequence of samples.
The bounds on the coordinates and the cosines are uniform in these phases. -/
theorem prime_phase_samples (all : ResidueGrowth.Grid.AllNatural) (J : ℕ) (hJ : 100000 ≤ J)
    (α : ℝ) (hα : 256 ≤ α * (primeDelta J)^2)
    (γ : ℝ) (hγ : γ ≠ 0) (θ : ℕ → ℝ) :
    ∃ T U : ℕ → ℝ, Tendsto T atTop atTop ∧ Tendsto U atTop atTop ∧
      U =o[atTop] T ∧
      Tendsto (fun A => cos (γ*U A + θ ⌊α*T A⌋₊)) atTop (𝓝 1) ∧
      ∀ᶠ A in atTop, primeSum α (log q) (U A) ⌊α*T A⌋₊ - log q ≤
        2 * exp (-primeKappa J * T A) := by
  let T := fun A => log (Xval (base J A) (base J A ^ J))
  let D := 2*π/|γ|
  let E := fun A => √(T A)+(phaseWidth A*T A+2)*D
  let P := fun (A : ℕ) (x : ℝ) =>
    √(T A) ≤ x ∧ x ≤ E A ∧ |cos (γ*x + θ ⌊α*T A⌋₊)-1| ≤ |γ| * phaseWidth A
  have hT : Tendsto T atTop atTop := primeT_tendsto J
  have he : Tendsto (fun A => E A/T A) atTop (𝓝 0) := phase_limit hT D
  have hd : 0 < D := by unfold D; positivity
  have bb := primeBase_tendsto J
  have logs : Tendsto (fun A => log (base J A)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp bb)
  have bands : ∀ᶠ A : ℕ in atTop,
      let b := base J A
      ∃ H : Band, RegularH b (b^J) (4/(A:ℝ)) H ∧
        ∀ s ∈ H.carrier, 1 ≤ s ∧ P A (log s) := by
    have hp : 0 < 2*(J:ℝ)+100 := by positivity
    filter_upwards [eventually_gt_atTop (0:ℕ),bb.eventually_gt_atTop 1,
      logs.eventually_ge_atTop 1,hT.eventually_gt_atTop 0,
      phaseWidth_limit.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
      phaseWidth_limit.eventually_le_const hd,
      he.eventually_le_const (one_div_pos.mpr hp)] with A pos hb hl ht sm sep span
    have fit : E A ≤ log (base J A) := by
      apply ((div_le_iff₀ ht).mp span).trans
      change 1/(2*(J:ℝ)+100) * log (Xval (base J A) (base J A^J)) ≤ _
      rw [primeLog J hb,←mul_assoc,one_div_mul_cancel hp.ne',one_mul]
    obtain ⟨hm,hmt⟩ := mlog (by omega : 1 ≤ J) hb hl
    exact phase_band hγ (θ ⌊α*T A⌋₊) hb hm hmt (sqrt_nonneg (T A))
      (by positivity) sm sep fit
  obtain ⟨U,ok⟩ := prime_select_sequence all J hJ α hα P bands
  refine ⟨T,U,hT,?_,?_,?_,?_⟩
  · exact tendsto_atTop_mono' atTop (ok.mono fun _ h => h.2.2.1.1)
      (tendsto_sqrt_atTop.comp hT)
  · have pos := hT.eventually_gt_atTop 0
    apply (isLittleO_iff_tendsto' (pos.mono fun _ h e => (h.ne' e).elim)).mpr
    exact tendsto_const_nhds.squeeze' he
      ((ok.and pos).mono fun _ h => div_nonneg h.1.1 h.2.le)
      ((ok.and pos).mono fun _ h => div_le_div_of_nonneg_right h.1.2.2.1.2.1 h.2.le)
  · have lower : Tendsto (fun A => 1-|γ| * phaseWidth A) atTop (𝓝 1) := by
      simpa using (phaseWidth_limit.const_mul |γ|).const_sub 1
    apply lower.squeeze' tendsto_const_nhds _ (Eventually.of_forall fun _ => cos_le_one _)
    filter_upwards [ok] with A h
    have err : |cos (γ*U A + θ ⌊α*T A⌋₊)-1| ≤ |γ| * phaseWidth A := h.2.2.1.2.2
    linarith only [(abs_le.mp err).1]
  · exact ok.mono fun _ h => h.2.2.2

end Disk
