module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Schedule
public import RH.Bounds.PrimePowers.High.Repeat

/-!
# Seeding the high sensors

Activate the midpoint of every interval in the given dilation band.
This is the only stage that needs an explicit bound on the budget of the prior history.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

private def hi : ℝ := s.b / s.X
private def lo : ℝ := (1 / s.b) / s.X

private lemma b_pos : 0 < (s.b : ℝ) := by exact_mod_cast s.b_pos
private lemma m_ge : 2 ≤ (s.m : ℝ) := by exact_mod_cast s.m_ge
private lemma m_pos : 0 < (s.m : ℝ) := by exact_mod_cast s.m_pos
private lemma b_ge : 2 ≤ (s.b : ℝ) := by exact_mod_cast s.b_ge

private lemma hi_pos : 0 < hi s := div_pos (b_pos s) s.X_pos
private lemma lo_pos : 0 < lo s := div_pos (one_div_pos.mpr (b_pos s)) s.X_pos

private lemma ratio : hi s / lo s = (s.b : ℝ) ^ 2 := by
  rw [hi, lo, div_div_div_cancel_right₀ s.X_pos.ne']
  field_simp

private lemma small : hi s * s.m < 1 / s.b := by
  have hm : 1 < (s.m : ℝ) := one_lt_two.trans_le (m_ge s)
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_lt_div_iff₀ s.X_pos (b_pos s), one_mul]
  calc
    _ = (s.m : ℝ) * (s.b : ℝ) ^ 2 := by ring
    _ < (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 100 :=
      mul_lt_mul_of_pos_of_nonneg' (lt_self_pow₀ hm (by decide))
        (pow_le_pow_right₀ hb (by decide)) (pow_pos (b_pos s) _) (sq_nonneg _)
    _ = _ := s.X_eq.symm

private lemma old_cost : hi s * budget s ≤ 1 / 2 := by
  have hb : 1 ≤ (s.b : ℝ) := one_le_two.trans (b_ge s)
  rw [hi, div_mul_eq_mul_div, div_le_div_iff₀ s.X_pos (by norm_num), one_mul, s.X_eq, budget]
  calc
    _ ≤ (s.b : ℝ) * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60) * s.b :=
      mul_le_mul_of_nonneg_left (b_ge s) (by positivity)
    _ = (s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 62 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (sq_nonneg _)

private lemma radius_gap : (radius P).outer ≤ P.c / 4 := min_le_right ..

private lemma core_gap : (radius P).inner ≤ (radius P).outer := by
  unfold Radius.inner
  linarith [(radius P).outer_pos]

private def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X

private lemma mid_apart {i j : ℝ × ℝ} (hi : i ∈ s.H.intervals) (hj : j ∈ s.H.intervals)
    (hne : i ≠ j) : 2 * (radius P).inner ≤ |mid s i - mid s j| := by
  have h : (radius P).inner ≤ P.c / 4 := core_gap.trans radius_gap
  have h₁ := s.regH.length i hi
  have h₂ := s.regH.length j hj
  unfold mid
  rcases s.H.separated i hi j hj hne with hij | hji
  · exact le_abs.mpr (Or.inr (by
      linarith [P.c_pos, log_le_log ((s.H.pos i hi).trans (s.H.lt i hi)) hij]))
  · exact le_abs.mpr (Or.inl (by
      linarith [P.c_pos, log_le_log ((s.H.pos j hj).trans (s.H.lt j hj)) hji]))

private def centers := s.H.intervals.image (mid s)

private lemma seed_keys (D : Finset (ℚ × ℚ))
    (hD : s.H.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) :
    let a := History.seed s.b s.m D
    a.positive ∧ a.centers = centers s ∧ D.card = s.H.card := by
  let toReal (p : ℚ × ℚ) := ((p.1:ℝ),(p.2:ℝ))
  let val (p : ℚ × ℚ) := p.1*p.2/((s.m:ℚ)^2*s.b^100)^2
  have hi : Function.Injective toReal := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa [toReal] using h
  have eq (p) (hp : p ∈ D) : exp (mid s (toReal p))^2 = (val p : ℝ) := by
    have hm : toReal p ∈ s.H.intervals := hD.symm ▸ Finset.mem_image_of_mem _ hp
    have hx := s.H.pos _ hm
    have hy := hx.trans (s.H.lt _ hm)
    rw [← exp_nat_mul]
    unfold mid
    rw [show ((2:ℕ):ℝ) * ((log (toReal p).1 + log (toReal p).2)/2 - log s.X) =
          log (toReal p).1 + log (toReal p).2 - ((2:ℕ):ℝ)*log s.X by push_cast;ring]
    rw [exp_sub,exp_add,exp_log hx,exp_log hy,exp_nat_mul,exp_log s.X_pos,s.X_eq]
    unfold val
    push_cast
    rfl
  refine ⟨⟨by change 0 < (2:ℕ);decide,?_⟩,?_,?_⟩
  · intro y hy
    have hy' : y ∈ D.image val := by
      have := List.mem_toFinset.mpr hy
      simpa only [History.seed,Finset.sort_toFinset] using this
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy'
    exact Rat.cast_pos.mp (show (0:ℝ) < val p by rw [← eq p hp]; positivity)
  · unfold centers
    simp only [History.Roots.centers,History.Roots.keys,History.seed,Finset.sort_toFinset,
      hD,Finset.image_image]
    exact Finset.image_congr (fun p hp => History.center_eq (by decide : 0 < 2) (eq p hp))
  · rw [Band.card,hD,Finset.card_image_of_injective _ hi]

private lemma count : (centers s).card = s.H.card := by
  refine Finset.card_image_iff.mpr ?_
  intro i hi j hj he
  by_contra hne
  have h := mid_apart s hi hj hne
  rw [he, sub_self, abs_zero] at h
  linarith [(radius P).inner_pos]

private lemma covered {z x : ℝ} (hz : z ∈ centers s)
    (hx : 0 < x) (h : |log x - z| ≤ (radius P).outer) :
    x * s.X ∈ s.H.carrier := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hmid := abs_le.mp (h.trans radius_gap)
  unfold mid at hmid
  apply s.H.interval_subset hi
  have hlen := s.regH.length i hi
  have hi₁ := s.H.pos i hi
  have hi₂ := hi₁.trans (s.H.lt i hi)
  have hx' := mul_pos hx s.X_pos
  rw [Set.mem_Icc, ← log_le_log_iff hi₁ hx', ← log_le_log_iff hx' hi₂, log_mul hx.ne' s.X_pos.ne']
  constructor <;> linarith [P.c_pos]

private lemma bounds {x : ℝ} (h : x * s.X ∈ s.H.carrier) :
    x ∈ Set.Icc (lo s) (hi s) :=
  ⟨(div_le_iff₀ s.X_pos).mpr (s.regH.subset h).1,
    (le_div_iff₀ s.X_pos).mpr (s.regH.subset h).2⟩

private def empty : Band := ⟨∅, by simp, by simp, by simp⟩

private lemma carrier_empty : empty.carrier = ∅ := by simp [Band.carrier, empty]

private lemma primes_empty (x : ℝ) : empty.primes x = ∅ := by
  ext
  simp [Band.mem_primes, carrier_empty]

/-- The entire first batch costs at most one per lane. Its spread costs
a factor b². The same gain 8 log m as in the final batch pays for it. -/
public lemma startup (D : Finset (ℚ × ℚ))
    (hH : s.H.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ)))) {d : ℕ} {C : ℝ}
    (hex : BandExcess s.b s.m q s.H s.core d dLog)
    (hg : 2 ≤ 8 * log s.m)
    (margin : C + 8 * log s.m ≤ s.b)
    (he : 8 * exp (-(8 * log s.m) / 2) * s.H.card * (s.b : ℝ)^2 ≤ 1/2) :
    let a := History.seed s.b s.m D
    let hist := [a.block .first]
    let K := seedBound s.b s.m
    ∃ cap : ℝ, 2 * exp cap < 1 / s.b ∧
      1 ≤ (K:ℝ) * exp cap ∧ Fits (radius P) hist K ∧
      Pool (radius P) cap .first hist a.centers ∧
      a.centers.card = s.H.card ∧ a.positive ∧ D.card = s.H.card ∧
      hist.flatten.length = D.card ∧ Plan s (height s d C) hist [] 1 := by
  let a := History.seed s.b s.m D
  let block : Block := a.block .first
  obtain ⟨good,centers_eq,card⟩ := seed_keys s D hH
  have size : block.length = s.H.card := by
    rw [History.Roots.length_block]
    have u := History.Roots.card_keys good
    rw [centers_eq,count] at u
    simpa only [a,History.Roots.keys,History.seed,Finset.length_sort,Finset.sort_toFinset] using u.symm
  have mem {b} (hb : b ∈ block) : b.center ∈ centers s := by
    rw [← centers_eq]
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hz)
  have top (z) (hz : z ∈ centers s) : z + (radius P).outer ≤ log (hi s) := by
    apply (le_log_iff_exp_le (hi_pos s)).mpr
    apply (bounds s (covered s hz (exp_pos _) ?_)).2
    rw [log_exp, add_sub_cancel_left, abs_of_pos (radius P).outer_pos]
  have hp : Pool (radius P) (log (hi s)) .first [block] (centers s) := by
    constructor
    · intro z hz y hy ne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact mid_apart s hi hj (fun h => ne (congrArg _ h))
    · exact fun z hz => (add_le_add_right core_gap _).trans (top z hz)
    · intro z hz
      rw [List.flatten_singleton]
      exact History.Roots.mem.mpr (centers_eq.symm ▸ hz)
  have hsur : Surplus s (height s d C) [] block empty (8*log s.m) (lo s) (hi s) := by
    refine ⟨hg, lo_pos s, hi_pos s, ?_, by simp [primes_empty],
      by simp [carrier_empty], ?_, ?_⟩
    · intro b hb
      exact bounds s (covered s (mem hb) (exp_pos _) (by
        rw [Batch.scale, log_exp, sub_self, abs_zero]; exact (radius P).outer_pos.le))
    · intro b hb x hx p hp'
      simp only [Band.mem_primes] at hp'
      have ihn : x ≤ hi s :=
        hx.2.trans ((le_log_iff_exp_le (hi_pos s)).mp (top _ (mem hb)))
      have h : x * s.m < x * p.val :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right ihn (m_pos s).le)
          ((small s).trans_le (s.regL.subset (s.regL.core_subset hp')).1)
      exact_mod_cast (mul_lt_mul_iff_right₀ (Batch.mem_window.mp hx).1).mp h
    · intro b hb x hx
      have h := hex (x * s.X) (covered s (mem hb) (Batch.mem_window.mp hx).1
        (Batch.mem_window.mp hx).2)
      change _ ≤ s.core.weight (x * s.X / s.X) dLog at h
      rw [mul_div_cancel_right₀ _ s.X_pos.ne'] at h
      rw [height, show empty.weight x dLog = 0 by simp [Band.weight, primes_empty], add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (m_pos s).le)
      rw [mul_add, mul_div_cancel₀ _ (m_pos s).ne', add_assoc]
      exact add_le_add_right margin _
  let K := seedBound s.b s.m
  have hb : 1 ≤ (s.b:ℝ) := one_le_two.trans (b_ge s)
  have e : (K:ℝ) * lo s = 1 := by
    unfold K seedBound lo
    rw [s.X_eq]
    push_cast
    have hb' := b_pos s
    have hm := m_pos s
    field_simp
  have fit : Fits (radius P) [block] K := by
    intro t ht
    rw [List.flatten_singleton] at ht
    have hl : lo s ≤ t.left (radius P) := by
      apply (bounds s (covered s (mem ht) (t.left_pos _) ?_)).1
      rw [Batch.left,log_exp,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (radius P).outer_pos]
    exact e.ge.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  refine ⟨log (hi s),?_,?_,fit,?_,centers_eq.symm ▸ count s,good,card,?_,?_⟩
  · rw [exp_log (hi_pos s)]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (m_ge s) (hi_pos s).le).trans_lt (small s)
  · rw [exp_log (hi_pos s)]
    have hl : lo s ≤ hi s :=
      div_le_div_of_nonneg_right ((div_le_self zero_le_one hb).trans hb) s.X_pos.le
    exact e.ge.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  · rw [centers_eq]
    exact hp
  · rw [List.flatten_singleton]
    exact size.trans card.symm
  have fee := Plan.add 0 (by simp [Fits]) hsur
  have hold := old_cost s
  have init : (chargeCap q s.m s.b ([]:Hist).flatten.length 0 : ℝ) = budget s := by
    simp [chargeCap,budget]
  rw [init] at fee
  refine fee.raise ?_
  rw [size,ratio]
  exact (add_le_add hold he).trans (by norm_num)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
