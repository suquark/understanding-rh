module
public import RH.Coefficients.FiniteCuts.Clock.Labels
public import RH.Coefficients.FiniteCuts.Tables.Packet
public import RH.Primes.Bands.Band

/-! A finite mesh for the logarithmic intervals of the low sensors. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

open Real Primes

variable {B : Band} {p ρ x : ℝ}

/-- Horizontal coordinates used by the narrow plan. -/
def near (B : Band) (p ρ : ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ x > (0:ℝ), x*p ∈ B.carrier ∧ |log t - log x| ≤ ρ/2}

/-- The entire interval will use the same witness ℓ in the low test. -/
def stripAt (p ρ ℓ : ℝ) : Set ℝ :=
  Icc (exp (log ℓ - ρ - log p)) (exp (log ℓ + ρ - log p))

lemma match_strip {ℓ t : ℝ} (hp : 0 < p) :
    t ∈ stripAt p ρ ℓ ↔ 0 < t ∧ |log (p*t) - log ℓ| ≤ ρ := by
  have pos : 0 < exp (log ℓ - ρ - log p) := exp_pos _
  constructor
  · rintro ⟨a,b⟩
    have ht := pos.trans_le a
    rw [← log_le_log_iff pos ht,log_exp] at a
    rw [← log_le_log_iff ht (exp_pos _),log_exp] at b
    rw [log_mul hp.ne' ht.ne',abs_le]
    exact ⟨ht,by constructor <;> linarith⟩
  · rintro ⟨ht,h⟩
    rw [log_mul hp.ne' ht.ne',abs_le] at h
    change _ ≤ t ∧ t ≤ _
    rw [← log_le_log_iff pos ht,← log_le_log_iff ht (exp_pos _),log_exp,log_exp]
    constructor <;> linarith

lemma mesh {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hρ : 0 < ρ) :
    ∃ U : Finset ℝ, (∀ ℓ ∈ U, ℓ ∈ Icc a b) ∧
      ∀ y ∈ Icc a b, ∃ ℓ ∈ U, |log y - log ℓ| ≤ ρ/2 := by
  let w := ρ/2
  have hw : 0 < w := half_pos hρ
  let f (i : ℕ) := exp (min (log b) (log a + i*w))
  let n := ⌊(log b - log a) / w⌋₊
  refine ⟨(Finset.range (n+1)).image f,?_,?_⟩
  · intro ℓ h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    unfold f
    rw [mem_Icc,← log_le_log_iff ha (exp_pos _),← log_le_log_iff (exp_pos _) (ha.trans_le hab),log_exp]
    exact ⟨le_min (log_le_log ha hab)
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hw.le)),min_le_left _ _⟩
  intro y hy
  have lo := log_le_log ha hy.1
  have hi := log_le_log (ha.trans_le hy.1) hy.2
  let i := ⌊(log y - log a) / w⌋₊
  have hi' : i ≤ n := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hi _) hw.le)
  refine ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi')),?_⟩
  have li : (i:ℝ) * w ≤ log y - log a :=
    (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr lo) hw.le))
  have ui : log y - log a < ((i:ℝ)+1)*w :=
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  change |log y - log (exp _)| ≤ w
  rw [log_exp,min_eq_right (show log a + i*w ≤ log b by linarith),abs_le]
  constructor <;> linarith

lemma centers (B : Band) (hp : 0 < p) (hρ : 0 < ρ) :
    ∃ U : Finset ℝ, (∀ ℓ ∈ U, ℓ ∈ B.carrier) ∧
      ∀ t ∈ near B p ρ, ∃ ℓ ∈ U, t ∈ stripAt p ρ ℓ := by
  have each (i : ↥B.intervals) := mesh (B.pos i i.property) (B.lt i i.property).le hρ
  choose U sub covers using each
  refine ⟨Finset.univ.biUnion U,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,hs⟩ := Finset.mem_biUnion.mp hv
    exact Set.mem_biUnion i.property (sub i v hs)
  rintro t ⟨ht,x,hx,hm,hd⟩
  obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp hm
  obtain ⟨ℓ,hℓ,close⟩ := covers ⟨i,hi⟩ (x*p) hx'
  refine ⟨ℓ,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hℓ⟩,(match_strip hp).mpr ⟨ht,?_⟩⟩
  rw [log_mul hx.ne' hp.ne',abs_le] at close
  rw [abs_le] at hd
  rw [log_mul hp.ne' ht.ne',abs_le]
  constructor <;> linarith


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
