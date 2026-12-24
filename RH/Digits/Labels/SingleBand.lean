import RH.Digits.Parameters.BinaryCompute
import RH.Primes.Bands.BandOps
import RH.Digits.Multiplicity.OneLine

/-! For a short row use the translated cells divided by 2m.
For a long row start at 1/(32mb³) and use one interval of ratio two.
Its e successive dyadic copies reach m²/(32mb³). -/
namespace UniformDigits.BinaryAngles
open BinaryCompute OAI.NumberTheory.ExtendedRiemannHypothesis Primes
noncomputable section

def cutoff (d : OneParameters.Input) : ℝ := ((32 : ℝ) * d.m * (d.b : ℝ)^3)⁻¹

theorem cutoff_pos (d : OneParameters.Input) : 0 < cutoff d := by
  have hm := d.m_pos
  have hb := d.b_pos
  unfold cutoff
  positivity

variable (d : Params) (L : Band)

private theorem twice_pos : 0 < 2 * (d.m : ℝ) :=
  mul_pos (by norm_num) (Nat.cast_pos.mpr d.m_pos)

private theorem cutoff_lt_twice : cutoff d < 2 * cutoff d := by
  linarith only [cutoff_pos d]

def bottom : Band :=
  if d.e = 1 then L.div (twice_pos d)
  else Band.single (cutoff_pos d) (cutoff_lt_twice d)

theorem bottom_fundamental (hf : L.Fundamental 2) : (bottom d L).Fundamental 2 := by
  unfold bottom
  split
  · exact hf.div _
  · exact Band.fundamental_single _ _ (by norm_num) rfl

theorem bottom_card : (bottom d L).card ≤ L.card + 1 := by
  unfold bottom
  split <;> simp

theorem bottom_late (he : d.e ≠ 1) {i : ℝ × ℝ} (hi : i ∈ (bottom d L).intervals) :
    i = (cutoff d, 2 * cutoff d) := by
  rw [bottom, ite_eq_right he] at hi
  exact Finset.mem_singleton.mp hi

theorem bottom_ratio (he : d.e ≠ 1) {i : ℝ × ℝ} (hi : i ∈ (bottom d L).intervals) :
    i.2 = 2 * i.1 := by
  rw [bottom_late d L he hi]

theorem bottom_cutoff (hs : L.carrier ⊆ Set.Icc (1 / (d.b:ℝ)) (d.b:ℝ))
    {x : ℝ} (hx : x ∈ (bottom d L).carrier) : cutoff d ≤ x := by
  rw [bottom] at hx
  split at hx
  · rw [Band.mem_carrier_div] at hx
    have hb : 1 ≤ (d.b:ℝ) := by exact_mod_cast d.b_pos
    have hm : 0 < (d.m:ℝ) := Nat.cast_pos.mpr d.m_pos
    have h0 : 0 < (d.b:ℝ) := zero_lt_one.trans_le hb
    have h := (div_le_iff₀ h0).mp (hs hx).1
    rw [cutoff, ← one_div, div_le_iff₀ (by positivity)]
    have hx0 : 0 ≤ x := by
      have := L.pos_of_mem hx
      exact nonneg_of_mul_nonneg_right this.le (twice_pos d)
    calc
      _ ≤ 2 * (d.m:ℝ) * x * d.b := h
      _ = x * (2 * d.m * (d.b:ℝ)) := by ring
      _ ≤ _ := by
        have hpow : (d.b:ℝ) ≤ (d.b:ℝ)^3 := le_self_pow₀ hb (by decide)
        gcongr
        norm_num
  · rw [Band.carrier_single] at hx
    exact hx.1

theorem bottom_left (hs : L.carrier ⊆ Set.Icc (1 / (d.b:ℝ)) (d.b:ℝ))
    {i : ℝ × ℝ} (hi : i ∈ (bottom d L).intervals) : cutoff d ≤ i.1 :=
  bottom_cutoff d L hs ((bottom d L).interval_subset hi ⟨le_rfl,((bottom d L).lt i hi).le⟩)

theorem bottom_top (he : d.e ≠ 1) :
    (2:ℝ)^(d.e-1) * (2 * cutoff d) = (d.m:ℝ)^2 * cutoff d := by
  have he' := d.band_choice.resolve_left (fun h => he h.1)
  have hp : 0 < d.e := he'.symm ▸ Nat.mul_pos (by decide) (Nat.mul_pos d.J_pos d.t_pos)
  have hm : (d.m:ℝ) = (2:ℝ)^(d.J*d.t) := by
    rw [d.digits, d.binary, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hm, ← pow_mul, he', Nat.mul_comm 2]

private theorem bottom_room : 2 * (d.b : ℝ) ≤ (d.m:ℝ)^2 * cutoff d := by
  have hb : 2 ≤ (d.b : ℝ) := by exact_mod_cast d.q_two.trans d.q_le_b
  have hb0 : 0 < (d.b : ℝ) := by linarith only [hb]
  have hm : 0 < (d.m : ℝ) := Nat.cast_pos.mpr d.m_pos
  have h : 64 * (d.b:ℝ)^4 ≤ (d.m:ℝ) := by
    calc
      _ = (2:ℝ)^6 * (d.b:ℝ)^4 := by norm_num
      _ ≤ (d.b:ℝ)^6 * (d.b:ℝ)^4 := by gcongr
      _ = (d.b:ℝ)^10 := (pow_add _ 6 4).symm
      _ ≤ (d.b:ℝ)^d.J := pow_le_pow_right₀ (by linarith only [hb]) (le_trans (by decide) d.large)
      _ = _ := by rw [OneParameters.Input.m, Nat.cast_pow]
  rw [cutoff, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = 64 * (d.b:ℝ)^4 * d.m := by ring
    _ ≤ (d.m:ℝ) * d.m := mul_le_mul_of_nonneg_right h hm.le
    _ = _ := (sq _).symm

/-- The line already has twice the required slope at both endpoints.
Allow a relative error m^(-10) before accounting for the prime strip. -/
theorem bottom_covers (sub : L.carrier ⊆ Set.Icc (1 / (d.b : ℝ)) (d.b : ℝ))
    {l : ℝ} (hl : l ∈ L.carrier) {p : ℝ × ℝ}
    (hp : (OneLine.Scale.ofInput d).D.box.Band p) :
    ∃ i ∈ (bottom d L).intervals, i.1 ≤ (1 + 1/(d.m:ℝ)^10)*(l*p.1) ∧
      (1 - 1/(d.m:ℝ)^10)*(l*p.1) ≤ (2:ℝ)^(d.e-1)*i.2 := by
  rw [OneLine.Scale.layout_eq] at hp
  have hq : d.layout.q = 2 := by
    change (d.q:ℝ) = 2
    rw [d.binary, Nat.cast_ofNat]
  have hb : 1 ≤ (d.b:ℝ) := by exact_mod_cast d.b_pos
  have hb0 : 0 < (d.b:ℝ) := zero_lt_one.trans_le hb
  have hm : 0 < (d.m:ℝ) := Nat.cast_pos.mpr d.m_pos
  obtain ⟨hlo,hhi⟩ := sub hl
  obtain ⟨ha,hz⟩ := d.layout.scaled_band hb0 hlo hhi hp
  rw [hq] at ha
  have hx : 0 < l * p.1 := (by positivity : 0 < 1 / (8 * 2 * d.layout.m * d.b:ℝ)).trans ha
  by_cases he : d.e = 1
  · obtain ⟨_,hr,hB⟩ := d.band_choice.resolve_right (by omega)
    have h2 : 2 ≤ (d.m:ℝ) := by exact_mod_cast d.q_two.trans d.q_le_m
    have hpp := (d.layout.band hp).1
    rw [hq] at hpp
    have herr : |p.1 - 1/(2*(d.m:ℝ))| ≤ 1/(d.m:ℝ)^10*p.1 := by
      have close := d.layout.narrow hr hp
      rw [hq] at close
      have b₀ : 0 < d.layout.B := d.layout.layout.B_pos
      change (d.m : ℝ)^40 ≤ d.layout.B at hB
      have cmp : 32 * (d.m:ℝ)^11 ≤ d.layout.B^4 := by
        calc
          _ ≤ (d.m:ℝ)^5 * (d.m:ℝ)^11 := by
            exact mul_le_mul_of_nonneg_right (by convert pow_le_pow_left₀ (by norm_num) h2 5 using 1; norm_num) (by positivity)
          _ ≤ ((d.m:ℝ)^40)^4 := by
            rw [← pow_add,← pow_mul]
            exact pow_le_pow_right₀ (by linarith) (by decide)
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hB _
      refine close.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hpp.le (by positivity)))
      change 2*(1/d.layout.B^4) ≤ 1/(d.m:ℝ)^10*(1/(8*2*d.m))
      field_simp
      linarith only [cmp]
    have bound := mul_le_mul_of_nonneg_left herr (L.pos_of_mem hl).le
    rw [←abs_of_nonneg (L.pos_of_mem hl).le, ← abs_mul,
      abs_of_pos (L.pos_of_mem hl),mul_sub,←div_eq_mul_one_div,abs_le] at bound
    have mem : l / (2 * d.m:ℝ) ∈ (bottom d L).carrier := by
      rw [bottom,ite_eq_left he,Band.mem_carrier_div,mul_div_cancel₀ _ (twice_pos d).ne']
      exact hl
    obtain ⟨i,hi,lo,up⟩ := (bottom d L).mem_carrier.mp mem
    refine ⟨i,hi,lo.trans ?_,?_⟩
    · linarith only [bound.1]
    · rw [he, Nat.sub_self, pow_zero, one_mul]
      exact le_trans (by linarith only [bound.2] : _ ≤ l / (2 * d.m:ℝ)) up
  · have left : l*p.1 ≤ (1 + 1/(d.m:ℝ)^10)*(l*p.1) :=
      le_mul_of_one_le_left hx.le (by simp)
    have right : (1 - 1/(d.m:ℝ)^10)*(l*p.1) ≤ l*p.1 :=
      mul_le_of_le_one_left hx.le (by simp)
    refine ⟨(cutoff d, 2 * cutoff d), ?_, le_trans ?_ left, right.trans (hz.le.trans ?_)⟩
    · rw [bottom, ite_eq_right he]
      exact Finset.mem_singleton_self _
    · apply le_trans _ ha.le
      rw [cutoff, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      change 8 * 2 * (d.m:ℝ) * (d.b:ℝ) ≤ _
      have hpow : (d.b:ℝ) ≤ (d.b:ℝ)^3 := le_self_pow₀ hb (by decide)
      gcongr
      norm_num
    · dsimp only
      rw [bottom_top d he]
      exact bottom_room d

end
end UniformDigits.BinaryAngles
