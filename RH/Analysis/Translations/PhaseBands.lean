import RH.Analysis.Translations.RowSamples

/-! Select intervals on the logarithmic axis before asking the arithmetic
test for a point. The frequency may have either sign. -/
noncomputable section
open Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace Disk

private lemma phase_origin {g : ℝ} (hg : 0 < g) (φ R : ℝ) :
    ∃ x, R ≤ x ∧ x ≤ R + 2*π/g ∧
      ∀ i : ℕ, cos (g * (x + (i:ℝ) * (2*π/g)) + φ) = 1 := by
  let n := ⌈(g*R+φ)/(2*π)⌉
  have hπ : 0 < 2*π := by positivity
  have l : (g*R+φ)/(2*π) ≤ n := Int.le_ceil _
  have r : (n:ℝ) < (g*R+φ)/(2*π)+1 := Int.ceil_lt_add_one _
  have lower := (div_le_iff₀ hπ).mp l
  have upper := mul_lt_mul_of_pos_right r hπ
  rw [add_mul,div_mul_cancel₀ _ hπ.ne'] at upper
  refine ⟨((n:ℝ)*(2*π)-φ)/g,(le_div_iff₀ hg).mpr (by linarith),?_,?_⟩
  · rw [div_le_iff₀ hg,add_mul,div_mul_cancel₀ _ hg.ne']
    linarith
  · intro i
    apply (cos_eq_one_iff _).mpr
    refine ⟨n+(i:ℤ),?_⟩
    push_cast
    field_simp
    ring

/-- Place ceil(ρ log m) closed log intervals of length ρ at successive
maxima of the cosine. The upper bound on their coordinates depends on
the frequency but is uniform in the prescribed phase φ. -/
theorem phase_band {b m : ℕ} {γ ρ R T : ℝ}
    (hγ : γ ≠ 0) (φ : ℝ) (hb : 1 < b) (hm : 1 ≤ log m) (hmT : log m ≤ T)
    (hR : 0 ≤ R) (hρ : 0 < ρ) (hsmall : ρ ≤ 1/2) (hsep : ρ ≤ 2*π/|γ|)
    (fit : R + (ρ*T+2)*(2*π/|γ|) ≤ log b) :
    ∃ H : Band, RegularH b m ρ H ∧
      ∀ s ∈ H.carrier, 1 ≤ s ∧ R ≤ log s ∧ log s ≤ R+(ρ*T+2)*(2*π/|γ|) ∧
        |cos (γ * log s + φ) - 1| ≤ |γ| *ρ := by
  have hp : 0 < |γ| := abs_pos.mpr hγ
  let D := 2*π/|γ|
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨ψ,hψ⟩ : ∃ ψ : ℝ, ∀ x, cos (γ*x+φ) = cos (|γ| *x+ψ) := by
    rcases hγ.lt_or_gt with hn|hp'
    · refine ⟨-φ,fun x => ?_⟩
      rw [abs_of_neg hn,show -γ*x + -φ = -(γ*x+φ) by ring,cos_neg]
    · exact ⟨φ,by simp [abs_of_pos hp']⟩
  obtain ⟨x₀,lo,hi,marks⟩ := phase_origin hp ψ R
  let n := ⌈ρ*log m⌉₊
  have lm : 0 < log m := zero_lt_one.trans_le hm
  have hn : (n:ℝ) ≤ ρ*log m+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hcount : (n:ℝ) ≤ ρ⁻¹*log m := by
    have two : (2:ℝ) ≤ ρ⁻¹ := by rw [←one_div,le_div_iff₀ hρ]; linarith
    exact hn.trans ((by nlinarith : ρ*log m+1 ≤ 2*log m).trans
      (mul_le_mul_of_nonneg_right two lm.le))
  have hfit : (n:ℝ) ≤ ρ*T+1 :=
    hn.trans (add_le_add_left (mul_le_mul_of_nonneg_left hmT hρ.le) _)
  let x (i : Fin n) := x₀ + (i.val:ℝ)*D
  let pair (i : Fin n) := (exp (x i),exp (x i+ρ))
  have hlt (i) : (pair i).1 < (pair i).2 := exp_lt_exp.mpr (lt_add_of_pos_right _ hρ)
  have sep {i j : Fin n} (ij : i < j) : (pair i).2 ≤ (pair j).1 := by
    apply exp_le_exp.mpr
    have step : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast ij
    change ρ ≤ D at hsep
    unfold x
    linarith [mul_le_mul_of_nonneg_right step hd.le]
  have mono : StrictMono (fun i => (pair i).1) := fun _ _ h => (hlt _).trans_le (sep h)
  let emb : Fin n ↪ ℝ × ℝ :=
    ⟨pair,fun _ _ e => mono.injective (congrArg Prod.fst e)⟩
  let H : Band :=
    { intervals := Finset.univ.map emb
      pos := by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
        exact exp_pos _
      lt := by
        intro z hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
        exact hlt _
      separated := by
        intro z hz w hw h
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hw
        exact (lt_or_gt_of_ne (ne_of_apply_ne _ h)).imp sep sep }
  have card : H.card = n := by simp [Band.card,H]
  have good : ∀ s ∈ H.carrier, 1 ≤ s ∧ R ≤ log s ∧ log s ≤ R+(ρ*T+2)*D ∧
      |cos (γ*log s+φ)-1| ≤ |γ| *ρ := by
    intro s hs
    have pos := H.pos_of_mem hs
    obtain ⟨z,hz,sl,sr⟩ := H.mem_carrier.mp hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    have left : x i ≤ log s := (le_log_iff_exp_le pos).mpr sl
    have right : log s ≤ x i + ρ := (log_le_iff_le_exp pos).mpr sr
    have lower : R ≤ log s :=
      (lo.trans (le_add_of_nonneg_right (show 0 ≤ (i.val:ℝ)*D by positivity))).trans left
    refine ⟨(log_nonneg_iff pos).mp (hR.trans lower),lower,?_,?_⟩
    · have step : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      change x₀ ≤ R+D at hi
      change ρ ≤ D at hsep
      unfold x at right
      linarith only [right,hi,hsep,mul_le_mul_of_nonneg_right (step.trans hfit) hd.le]
    · have peak : cos (γ*x i+φ) = 1 := (hψ _).trans (marks i)
      have h := abs_cos_sub_cos_le (γ*log s+φ) (γ*x i+φ)
      rw [peak,add_sub_add_right_eq_sub,←mul_sub,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr left)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
  refine ⟨H,⟨?_,?_,?_,?_⟩,good⟩
  · intro s hs
    have hg := good s hs
    have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
    exact ⟨(div_le_self zero_le_one hb'.le).trans hg.1,
      (log_le_log_iff (H.pos_of_mem hs) (zero_lt_one.trans hb')).mp (hg.2.2.1.trans fit)⟩
  · rw [card]
    exact Nat.le_ceil _
  · rw [card]
    exact hcount
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    change ρ ≤ log (exp (x i+ρ)) - log (exp (x i))
    simp

end Disk
