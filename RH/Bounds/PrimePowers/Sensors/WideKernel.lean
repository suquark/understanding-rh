import RH.Bounds.PrimePowers.Sensors.RampTicketBase

/-! We retain a closed interval of radius (B-A)/128 from every
failed [A,B]. Its length on the log axis is at least one 128th
of the original log length if B ≤ 2A. Use the smallest relative width in
the finite list so all the retained points can move simultaneously. -/

open RampTicket (readRatio readRatio_le readRatio_gt)
noncomputable section
open Finset Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped Classical
namespace Disk.Binary.Sensor

variable {J t : ℕ} {B : Band} {x p : ℝ}

private def middle (a : Piece B) : ℝ × ℝ :=
  (center a*(1-β a/16), center a*(1+β a/16))

private theorem included (a : Piece B) :
    lo a < (middle a).1 ∧ (middle a).1 < (middle a).2 ∧ (middle a).2 < hi a := by
  simp only [middle,lo,hi]
  refine ⟨?_,?_,?_⟩ <;> linarith only [mul_pos (center_pos a) (beta_pos a)]

private theorem bounds (a : Piece B) :
    a.val.1 < (middle a).1 ∧ (middle a).2 < a.val.2 :=
  ⟨(inside a).1.trans (included a).1,(included a).2.2.trans (inside a).2⟩

private theorem apart (a d : Piece B) (ne : a ≠ d) :
    (middle a).2 < (middle d).1 ∨ (middle d).2 < (middle a).1 := by
  rcases B.separated _ a.property _ d.property (fun e => ne (Subtype.ext e)) with h|h
  · exact .inl (((bounds a).2.trans_le h).trans (bounds d).1)
  · exact .inr (((bounds d).2.trans_le h).trans (bounds a).1)

def keptBand (B : Band) : Band where
  intervals := univ.image (middle (B:=B))
  pos _ ha := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    exact (B.pos _ a.property).trans (bounds a).1
  lt _ ha := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    exact (included a).2.1
  separated _ ha _ hd ne := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp hd
    exact (apart a d (fun e => ne (congrArg middle e))).imp le_of_lt le_of_lt

private theorem original (h : x ∈ (keptBand B).carrier) :
    ∃ a : Piece B, x ∈ Set.Icc (middle a).1 (middle a).2 := by
  obtain ⟨z,hz,mem⟩ := (keptBand B).mem_carrier.mp h
  change z ∈ univ.image (middle (B:=B)) at hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hz
  exact ⟨a,mem⟩

theorem keptBand_mem (hx : x ∈ (keptBand B).carrier) :
    ∃ a : Piece B, lo a ≤ x ∧ x ≤ hi a := by
  obtain ⟨a,l,r⟩ := original hx
  exact ⟨a,(included a).1.le.trans l,r.trans (included a).2.2.le⟩

private theorem injective : Function.Injective (middle (B:=B)) := by
  intro a d eq
  by_contra ne
  rcases apart a d ne with h|h <;> rw [eq] at h <;> exact h.not_ge (included d).2.1.le

theorem keptBand_card (B : Band) : (keptBand B).card ≤ B.card := by
  rw [Band.card,keptBand,card_image_of_injective _ injective,card_univ,Fintype.card_coe]
  exact le_rfl

private theorem middle_length (a : Piece B) (h : a.val.2 ≤ 2*a.val.1) :
    (log a.val.2-log a.val.1)/128 ≤ log (middle a).2-log (middle a).1 := by
  have pa := B.pos _ a.property
  have pb := pa.trans (B.lt _ a.property)
  have pc := pa.trans (bounds a).1
  have pd := pc.trans (included a).2.1
  have width : (middle a).2 - (middle a).1 = (a.val.2-a.val.1)/64 := by
    simp only [middle]
    linarith only [center_beta a]
  rw [← log_div pb.ne' pa.ne',← log_div pd.ne' pc.ne']
  calc
    _ ≤ (a.val.2/a.val.1-1)/128 :=
      div_le_div_of_nonneg_right (log_le_sub_one_of_pos (div_pos pb pa)) (by norm_num)
    _ = ((middle a).2-(middle a).1)/(2*a.val.1) := by rw [width]; field_simp; ring
    _ ≤ ((middle a).2-(middle a).1)/(middle a).2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (included a).2.1.le)
        pd ((bounds a).2.le.trans h)
    _ ≤ _ := by
      rw [sub_div,div_self pd.ne']
      simpa only [inv_div] using one_sub_inv_le_log_of_pos (div_pos pd pc)

theorem keptBand_length (h : ∀ a : Piece B, a.val.2 ≤ 2*a.val.1) :
    B.logLength/128 ≤ (keptBand B).logLength := by
  have sum : (∑ a : Piece B, (log a.val.2-log a.val.1)) = B.logLength :=
    B.intervals.sum_attach (fun d => log d.2 - log d.1)
  rw [← sum, Finset.sum_div, Band.logLength, keptBand, sum_image injective.injOn]
  exact sum_le_sum fun a _ => middle_length a (h a)

/-- Choose the prime once before varying the argument. -/
theorem keptBand_old
    (hx : 0 < x) (hp : 0 < p) (hit : x*p ∈ (keptBand B).carrier) :
    ∃ a : Piece B, ∀ y > (0:ℝ), |log y-log x| ≤ log (readRatio B) →
      y*p ∈ Set.Icc (keepL a) (keepR a) := by
  obtain ⟨a,l,r⟩ := original hit
  let v := readRatio B
  have hv := zero_lt_one.trans (readRatio_gt B)
  have lg : 1-β a/12 > 0 := by linarith only [beta_lt a]
  have left : keepL a * v ≤ (middle a).1 := by
    rw [keepL,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (center_pos a).le
    apply (mul_le_mul_of_nonneg_left (readRatio_le a) lg.le).trans
    nlinarith only [beta_pos a]
  have right : (middle a).2 * v ≤ keepR a := by
    simp only [middle,keepR,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (center_pos a).le
    have pos := beta_pos a
    apply (mul_le_mul_of_nonneg_left (readRatio_le a) (by positivity)).trans
    nlinarith only [pos,beta_lt a]
  refine ⟨a,fun y hy near => ?_⟩
  have le {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (step : log u-log w ≤ log v) :
      u*p ≤ w*p*v := by
    have a : u ≤ w*v := by
      rw [← log_le_log_iff hu (mul_pos hw hv),log_mul hw.ne' hv.ne']
      linarith only [step]
    rw [mul_right_comm w p]
    exact mul_le_mul_of_nonneg_right a hp.le
  have low := le hx hy (by rw [abs_sub_comm] at near; exact (abs_le.mp near).2)
  have high := le hy hx (abs_le.mp near).2
  exact ⟨(mul_le_mul_iff_left₀ hv).mp (left.trans (l.trans low)),
    high.trans ((mul_le_mul_of_nonneg_right r hv.le).trans right)⟩

end Disk.Binary.Sensor
end
