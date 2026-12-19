module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Schedule
import RH.Bounds.PrimePowers.High.Seed
import RH.Bounds.PrimePowers.High.RoofPhases
import RH.Bounds.PrimePowers.High.Propagate

/-!
# Scheduling the three stages

Use all the midpoints, then a fixed multiple of their count. The first and last
costs follow from one bound on m³ exp(-4 log m).

See `Seed` for the first stage and `Propagate` for each subsequent step.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams}

private lemma decay {m : ℝ} (hm : 16 ≤ m) :
    m ^ 3 * exp (-(8 * log m) / 2) ≤ 1 / 16 := by
  have hp : 0 < m := by linarith
  rw [show -(8 * log m) / 2 = -(↑(4 : ℕ) * log m) by push_cast; ring]
  rw [exp_neg, exp_nat_mul, exp_log hp]
  field_simp
  exact hm

/-- A fixed multiple of the number of old centers suffices.
The first gain covers a bounded height error, leaving gain g per center. -/
private lemma cheap_repeat {g x : ℝ} {T : ℕ} (hg : 0 < g) (hx : 0 ≤ x)
    (h : 144 * T ≤ g^2*x) :
    T*x * (9 * exp (-(g*x)/2)) ≤ 1 := by
  have he : (g*x/4)^2 ≤ exp (g*x/2) := by
    rw [show g*x/2 = g*x/4 + g*x/4 by ring, exp_add, ← sq]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (g*x/4)]) _
  rw [neg_div, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right h hx]

/-- The input bound C+1 ≤ log m suffices for the fee estimate used at
every stage. No extra regularity of the chosen scales is needed. -/
private lemma height_cap {d : ℕ} {C : ℝ} (s : Scale q P) (hd : 0 < d)
    (hC : C + 1 ≤ log s.m) : height s d C ≤ s.m * (q:ℝ) := by
  have hq : 1 ≤ q := by
    by_contra! he
    have hx := Nat.pow_le_pow_left he.le s.u
    rw [← s.m_pow,one_pow] at hx
    exact (show 2 ≤ s.m from s.m_ge).not_gt (by omega)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have ht : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hx := (div_le_self (log_nonneg hq') ht).trans
    (log_le_sub_one_of_pos (one_pos.trans_le hq'))
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  unfold height
  linarith only [mul_le_mul_of_nonneg_left hx hm.le,hC,log_le_sub_one_of_pos hm]

/-- T extra centers per interval fund the last gain of 8 log m. -/
lemma record_bands {d A : ℕ} {C : ℝ} (hd : 0 < d) (s : Scale q P)
    (heq : (radius P).inner/(2*d) = 1 / (divisor A d:ℝ))
    (hT : 10 * (d:ℝ) ≤ (radius P).inner * repeats A d * P.c)
    (hl : 1 ≤ log s.m) (hC : C + 1 ≤ log s.m)
    (hgain : max 2 (C + 1) ≤ ((radius P).inner / (2*d)) * s.H.card)
    (he : 144 * repeats A d ≤ ((radius P).inner / (2*d))^2 * s.H.card)
    (hmax : (s.H.card : ℝ) ≤ s.m)
    (margin : 9 * log s.m ≤ s.b)
    (hm : 16 ≤ (s.m:ℝ)) :
    Admission s d A C := by
  let T := repeats A d
  intro ell n D hH pick joint hex hell npos hn
  have tags := History.later_positive q s.b s.m A d pick D hell npos
  let g := (radius P).inner / (2*d)
  have hp := (radius P).inner_pos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hg : 0 < g := by unfold g; positivity
  have last : 2 ≤ 8 * log s.m := by linarith only [hl]
  have hb : (s.b : ℝ) ≤ s.m := by exact_mod_cast s.b_le_m
  have first : 8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ)^2 ≤ 1/2 := calc
    _ ≤ 8 * exp (-(8 * log s.m) / 2) * s.m * (s.m : ℝ)^2 := by gcongr
    _ ≤ _ := by linarith only [decay hm]
  have hF' : exp (8 * log s.m / 2) ≤ ((s.m ^ 4:ℕ):ℝ) := by
    rw [show (8:ℝ) * log s.m / 2 = ((4:ℕ):ℝ)*log s.m by push_cast;ring,
      exp_nat_mul,exp_log (by exact_mod_cast s.m_pos : 0 < (s.m:ℝ)),Nat.cast_pow]
  obtain ⟨cap,hcap,hK,fit₁,p₁,c₁,tag₁,card,len₁,h₁⟩ :=
    startup (C:=C) s D hH hex last (by linarith only [hC,margin]) first
  let K := seedBound s.b s.m
  have hF : exp (g*s.H.card/2) ≤ (initialFactor A d D.card:ℝ) := by
    have ht : (1:ℝ)/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have e : initialFactor A d D.card = 2^⌈g*s.H.card⌉₊ := by
      rw [initialFactor,card,show g = _ from heq,one_div,inv_mul_eq_div]
      congr 1
      have cast (x : ℚ) : ⌈x⌉₊ = ⌈(x:ℝ)⌉₊ := by
        refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.ceil_le.mpr ?_)
        · exact_mod_cast Nat.le_ceil (x:ℝ)
        · exact_mod_cast Nat.le_ceil x
      rw [cast]
      push_cast
      rfl
    rw [e,Nat.cast_pow,Nat.cast_ofNat,← log_le_log_iff (exp_pos _) (by positivity),
      log_exp,log_pow]
    exact (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  obtain ⟨ht,hmin⟩ := max_le_iff.mp hgain
  have next := p₁.resume (C:=C) (N:=D.card) s hcap tag₁ hell hF joint Stage.first_canBack ht (by
    rw [c₁,show (radius P).inner*s.H.card/d = 2*(g*s.H.card) by unfold g; field_simp]
    change C + 1 ≤ g * s.H.card at hmin
    linarith only [hmin])
  obtain ⟨kle,fit₂,p₂,c₂,h₂⟩ := next.pool cap (T * D.card) fit₁ hK len₁ hell npos
  have cheap := cheap_repeat hg (Nat.cast_nonneg s.H.card) he
  have last_h := p₂.resume (C:=C) (N:=D.card+T*D.card) s hcap tags.1 hell hF' joint Stage.second_canBack last (by
    rw [c₂,card,Nat.cast_mul,le_div_iff₀ hd']
    have h₁ := mul_le_mul_of_nonneg_right hT (show 0 ≤ log s.m by linarith)
    have h₂ := mul_le_mul_of_nonneg_left s.regH.le_card
      (show 0 ≤ (radius P).inner * T by positivity)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hC hd'.le,
      mul_nonneg hd'.le (show 0 ≤ log s.m by linarith)])
  obtain ⟨_,_,_,_,h₃⟩ := last_h.pool cap n fit₂
    (hK.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kle) (exp_pos _).le)) (by
    rw [List.flatten_append,List.length_append,History.Roots.later_flat,
      History.Roots.length_block,len₁,Nat.add_comm]
    exact congrArg (D.card + ·) (History.Round.length_run ..)) hell npos
  have cheap₃ : (n : ℝ) * (9 * exp (-(8*log s.m)/2)) ≤ 1 := calc
    _ ≤ ((s.m^3:ℕ):ℝ) * (9 * exp (-(8*log s.m)/2)) := by gcongr
    _ ≤ _ := by rw [Nat.cast_pow];linarith only [decay hm]
  refine ⟨⟨tag₁,tags⟩, height_cap s hd hC, ?_⟩
  have low := h₂.raise (show ((T * D.card:ℕ):ℝ) * (9 * exp (-(g*s.H.card)/2)) ≤ 1 by
    rw [card,Nat.cast_mul];exact cheap)
  exact ((h₃.raise cheap₃).join (low.join h₁)).raise (by norm_num)

/-- A lower bound on the number of first-stage intervals. -/
@[expose] public def enough (A d W : ℕ) : ℕ :=
  max (max 2 (W+1) * divisor A d) (144 * repeats A d * (divisor A d)^2)

/-- The base cutoff controls the costs proportional to log m = J log b. -/
@[expose] public def baseCut (A J : ℕ) : ℕ := max (8000*A) ((2*(9+2*A)*J)^2)

/-- For m = q^u, the exponent cutoff forces sufficiently many first intervals. -/
@[expose] public def expCut (A d W : ℕ) : ℕ := 4*A*enough A d W

private lemma scale_upper {A : ℕ} (s : Scale q P) (hb : baseCut A P.J ≤ s.b) :
    (9 + 2*(A:ℝ)) * log s.m ≤ s.b := by
  have h0 : 0 < (s.b:ℝ) := by exact_mod_cast s.b_pos
  have hs : 2*(9+2*(A:ℝ))*P.J ≤ √(s.b:ℝ) :=
    (le_sqrt (by positivity) h0.le).mpr (by exact_mod_cast (max_le_iff.mp hb).2)
  have hlog : log s.b ≤ 2 * √(s.b:ℝ) := by
    have h := log_le_self (sqrt_nonneg (s.b:ℝ))
    rw [log_sqrt h0.le] at h
    linarith
  rw [s.m_eq,Nat.cast_pow,log_pow]
  calc
    _ ≤ (9+2*(A:ℝ)) * (P.J * (2 * √(s.b:ℝ))) := by gcongr
    _ = 2*(9+2*(A:ℝ))*P.J * √(s.b:ℝ) := by ring
    _ ≤ √(s.b:ℝ) * √(s.b:ℝ) := by gcongr
    _ = (s.b:ℝ) := mul_self_sqrt h0.le

/-- Apply the finite schedule at one scale selected by two integer tests.
The test has no implicit analytic threshold. -/
public theorem record_schedule {C : ℝ} {A W d : ℕ} (s : Scale q P)
    (hq : 1 < q) (hd : 0 < d) (hA : 0 < A) (hc : P.c = 1/(2*A))
    (hW : C ≤ W) (hb : baseCut A P.J ≤ s.b) (hu : expCut A d W ≤ s.u) :
    Admission s d A C := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  have hp : 0 < (A:ℝ) := one_pos.trans_le ha
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr : (radius P).inner = 1 / (8000*A) := by
    have h : P.c ≤ 1 := by
      rw [hc,div_le_iff₀ (by positivity)]
      linarith
    change min (1/4) (P.c / 4) / 1000 = _
    rw [min_eq_right (show P.c/4 ≤ (1:ℝ)/4 by linarith),hc]
    field_simp
    ring
  have heq : (radius P).inner/(2*d) = 1 / ((divisor A d:ℕ):ℝ) := by
    rw [hr,divisor]
    push_cast
    field_simp
    ring
  have hv : 0 < ((divisor A d:ℕ):ℝ) := by unfold divisor; positivity
  have ht : 10 * (d:ℝ) ≤ (radius P).inner * repeats A d * P.c := by
    rw [hr,hc,repeats]
    push_cast
    apply le_of_eq
    field_simp
    ring
  have lower : 2 * A * (enough A d W:ℝ) ≤ log s.m := by
    have l : 1/2 ≤ log q := by
      have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
      linarith [log_le_log (by norm_num) hh, one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    have hu' : 4 * (A:ℝ) * enough A d W ≤ s.u := by exact_mod_cast hu
    rw [s.m_pow,Nat.cast_pow,log_pow]
    linarith only [hu',mul_le_mul_of_nonneg_left l (Nat.cast_nonneg s.u)]
  have hN : (enough A d W:ℝ) ≤ s.H.card := by
    refine le_trans ?_ s.regH.le_card
    rw [hc,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact lower
  have h₁ : max 2 ((W:ℝ)+1) * divisor A d ≤ (enough A d W:ℝ) := by
    unfold enough
    push_cast
    exact le_max_left ..
  have h₂ : 144 * repeats A d * ((divisor A d:ℕ):ℝ)^2 ≤ (enough A d W:ℝ) := by
    unfold enough
    push_cast
    exact le_max_right ..
  have hgain : max 2 (C+1) ≤ (radius P).inner/(2*d)*s.H.card := by
    rw [heq,one_div,inv_mul_eq_div,le_div_iff₀ hv]
    refine le_trans ?_ (h₁.trans hN)
    gcongr
  have hfee : 144 * repeats A d ≤ ((radius P).inner/(2*d))^2*s.H.card := by
    rw [heq,one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact h₂.trans hN
  have hw : max 2 ((W:ℝ)+1) ≤ log s.m := by
    have hD : 1 ≤ ((divisor A d:ℕ):ℝ) := by
      exact_mod_cast (show 0 < divisor A d by unfold divisor; positivity)
    exact (le_mul_of_one_le_right (by positivity) hD).trans
      (h₁.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [ha])).trans lower))
  obtain ⟨hl,hC⟩ := max_le_iff.mp hw
  have hm : 8000*(A:ℝ) ≤ s.m := by exact_mod_cast ((max_le_iff.mp hb).1.trans s.b_le_m)
  have upper := scale_upper s hb
  have margin : 9 * log s.m ≤ s.b := by
    linarith only [upper,mul_nonneg hp.le (log_natCast_nonneg s.m)]
  have size : (s.H.card:ℝ) ≤ s.m := by
    refine s.regH.card_le.trans (le_trans ?_ (Nat.cast_le.mpr s.b_le_m))
    rw [hc,one_div,inv_inv]
    linarith only [upper,hl]
  exact record_bands hd s heq ht (by linarith only [hl]) (by linarith only [hC,hW])
    hgain hfee size margin (by linarith only [hm,ha])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
