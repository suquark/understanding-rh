module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Coefficients.FiniteCuts.Clock.Labels
public import RH.Coefficients.FiniteCuts.Tables.Packet
public import RH.Primes.Bands.Band

/-! Closed cells enlarged in the logarithmic coordinate. -/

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

/-- All positive coordinates within the permitted relative change of one cell. -/
def cellWindow (p ρ : ℝ) (a : ℝ × ℝ) : Set ℝ :=
  Icc (exp (log a.1 - ρ/2 - log p)) (exp (log a.2 + ρ/2 - log p))

lemma cellWindow.ordered {a : ℝ × ℝ} (ha : a ∈ B.intervals) (hρ : 0 < ρ) :
    exp (log a.1 - ρ/2 - log p) ≤ exp (log a.2 + ρ/2 - log p) := by
  exact exp_le_exp.mpr (by linarith only [hρ,log_le_log (B.pos a ha) (B.lt a ha).le])

lemma cellWindow.inside {a : ℝ × ℝ} (ha : a ∈ B.intervals)
    (hp : 0 < p) (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ cellWindow p ρ a) :
    ∃ ℓ ∈ B.carrier, t ∈ stripAt p ρ ℓ := by
  obtain ⟨hl,hr⟩ := ht
  rcases le_total (p*t) a.1 with lo|lo
  · refine ⟨a.1,Set.mem_biUnion ha ⟨le_rfl,(B.lt a ha).le⟩,?_,?_⟩
    · exact (exp_le_exp.mpr (by linarith only [hρ] : log a.1 - ρ - log p ≤
        log a.1 - ρ/2 - log p)).trans hl
    rw [← log_le_log_iff ((exp_pos _).trans_le hl) (exp_pos _),log_exp]
    have h := log_le_log (mul_pos hp ((exp_pos _).trans_le hl)) lo
    rw [log_mul hp.ne' ((exp_pos _).trans_le hl).ne'] at h
    linarith only [h,hρ]
  rcases le_total (p*t) a.2 with hi|hi
  · exact ⟨p*t,Set.mem_biUnion ha ⟨lo,hi⟩,(match_strip hp).mpr
      ⟨(exp_pos _).trans_le hl,by simpa using hρ.le⟩⟩
  refine ⟨a.2,Set.mem_biUnion ha ⟨(B.lt a ha).le,le_rfl⟩,?_,?_⟩
  · rw [← log_le_log_iff (exp_pos _) ((exp_pos _).trans_le hl),log_exp]
    have h := log_le_log ((B.pos a ha).trans (B.lt a ha)) hi
    rw [log_mul hp.ne' ((exp_pos _).trans_le hl).ne'] at h
    linarith only [h,hρ]
  · exact hr.trans (exp_le_exp.mpr (by linarith only [hρ]))

lemma near.cover (hp : 0 < p) : near B p ρ ⊆ ⋃ a ∈ B.intervals, cellWindow p ρ a := by
  rintro t ⟨ht,x,hx,hm,hd⟩
  obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hm
  have lo := log_le_log (B.pos a ha) h.1
  have hi := log_le_log (mul_pos hx hp) h.2
  rw [log_mul hx.ne' hp.ne'] at lo hi
  rw [abs_le] at hd
  refine Set.mem_biUnion ha ⟨?_,?_⟩
  · rw [← log_le_log_iff (exp_pos _) ht,log_exp]
    linarith only [lo,hd]
  · rw [← log_le_log_iff ht (exp_pos _),log_exp]
    linarith only [hi,hd]

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
