import Supplement.Recovery.RecoveryDecay

/-! The two principal parts give one real cosine. Use their sum of
multiplicities and keep the translation fixed across the four indices. -/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Disk.PrimePoles Disk.PrimeRadius Metric OAI.NumberTheory.ExtendedRiemannHypothesis.Primes Ordinary
namespace Disk.Recovery

variable {α c : ℝ} {a : ℂ}

def multiplicity (α : ℝ) (a : ℂ) : ℝ :=
  ((count (arg α a) : ℝ) + count (arg α (conj a))) / 2

def amplitude (α c : ℝ) (a : ℂ) (n : ℕ) : ℂ :=
  (multiplicity α a : ℂ) * unitTerm α c (shift n) a n

def data (α c : ℝ) (n j : ℕ) := coeff α c (shift n) (n+j)

lemma shift_eq (n : ℕ) : shift n = (⌊Real.sqrt (n:ℝ)⌋₊ : ℕ) := by
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  rfl

lemma amplitude_eq (hne : a ≠ 1) (α c : ℝ) (n j : ℕ) :
    (poleTerm α c (shift n) a (n+j)).re + (poleTerm α c (shift n) (conj a) (n+j)).re =
      wave (amplitude α c a n) a⁻¹ j := by
  have eq : unitTerm α c (shift n) a (n+j) = unitTerm α c (shift n) a n * a⁻¹^j := by
    rw [unitTerm,unitTerm,pow_add,div_mul_eq_div_div,inv_pow,← div_eq_mul_inv]
  rw [poleTerm_re,poleTerm_re,unitTerm_conj _ _ _ hne,eq,wave,amplitude,mul_assoc,Complex.re_ofReal_mul]
  unfold multiplicity
  ring

theorem Nearest.amplitude_size (h : Nearest α a) (ha : 0 < α) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, ‖amplitude α c a n‖ =
      L * Real.exp (α*(a.re-1)*shift n) / ‖a‖^n := by
  have right := (inside_zero ha (h.inside.trans_le (outer_le ha)) h.root).1
  have ma := count_pos ha h.inside h.root
  have pos : 0 < multiplicity α a := by unfold multiplicity; positivity
  have wp := norm_pos_iff.mpr (weight_ne ha hc right)
  have np : 0 < ‖a‖ := zero_lt_one.trans (right.trans_le (Complex.re_le_norm _))
  refine ⟨multiplicity α a * ‖weight α c 0 a‖ / ‖a‖,by positivity,fun n => ?_⟩
  rw [amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,unitTerm,
    norm_div,norm_div,norm_neg,norm_pow,weight_shift,norm_mul,expo_norm]
  ring

theorem Nearest.asymptotic (h : Nearest α a) (rh : RiemannHypothesis)
    (ha : 0 < α) (hc : 0 < c) :
    (∀ n, amplitude α c a n ≠ 0) ∧ Near (data α c) (amplitude α c a) a⁻¹ := by
  classical
  obtain ⟨R,hl,hr,hz⟩ := h.gap rh ha
  have right := (inside_zero ha (h.inside.trans_le (outer_le ha)) h.root).1
  have large := right.trans_le (Complex.re_le_norm a)
  have pos := zero_lt_one.trans large
  have diff : a ≠ conj a := fun e => h.pos.ne' (Complex.conj_eq_iff_im.mp e.symm)
  let S : Finset ℂ := {a,conj a}
  have region : Region α R S := by
    refine ⟨ha,?_,hr,?_,?_⟩
    · rw [← coord rh ha h.inside h.root]
      exact (Complex.re_le_norm a).trans_lt hl
    · simp only [S,Finset.mem_insert,Finset.mem_singleton]
      rintro b (rfl|rfl)
      · exact ⟨large,hl⟩
      · rw [Complex.norm_conj]
        exact ⟨large,hl⟩
    intro z hR eq
    simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hz z hR eq
  obtain ⟨M,hM,bound⟩ := region.estimate rh hc
  obtain ⟨L,hL,norm⟩ := h.amplitude_size ha hc
  have nz (n : ℕ) : 0 < ‖amplitude α c a n‖ := norm n ▸ by positivity
  refine ⟨fun n => norm_pos_iff.mp (nz n),?_⟩
  intro j _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (decay pos hl hM hL (α*(R-1)) (α*(a.re-1)) j) (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [norm_div, Real.norm_of_nonneg (nz n).le, norm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have le := (Complex.abs_re_le_norm _).trans
    (bound (shift n) (Nat.cast_nonneg _) (n+j))
  simpa only [remainder,S,Finset.sum_pair diff,Complex.sub_re,Complex.ofReal_re,
    Complex.add_re,amplitude_eq (ne_one large),Real.norm_eq_abs,data] using le

end Disk.Recovery
end
