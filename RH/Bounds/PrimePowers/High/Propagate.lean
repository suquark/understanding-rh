module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.High.Schedule
public import RH.Bounds.PrimePowers.High.Repeat

/-!
# Propagation using an installed pool

Given a pool of installed batches at the previous stage, we can use the union of
their half-cores as a boost band. The joint window estimate then gives a surplus
for adding an individual batch, whenever sufficiently far out (center sufficiently
negative). Importantly, this works given any intervening history containing the
installed pool. This step requires no uniformity in the band's density bound and
no uniform bound on the budget as the history grows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}

private lemma halfPair_injective (r : Radius) : Function.Injective (halfPair r) := by
  intro x y he
  exact sub_left_inj.mp (exp_injective (congrArg Prod.fst he))

private def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))

private lemma Pool.boost (hp : Pool r cap stage hist centers) (hnext : stage.CanBack stage')
    : (boostBand hp).logLength = r.inner * centers.card ∧
      ∀ t ∈ (boostBand hp).carrier, t ≤ exp cap ∧ backed r hist stage' t := by
  constructor
  · simp only [Band.logLength, boostBand, Finset.sum_image (halfPair_injective r).injOn]
    simp only [halfPair, log_exp, show ∀ z : ℝ, z + r.inner / 2 - (z - r.inner / 2) = r.inner
      by intros; ring]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  · intro t ht
    obtain ⟨i, hi, ht⟩ := (boostBand hp).mem_carrier.mp ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    refine ⟨ht.2.trans ?_, _, hp.used z hz, hnext, ht⟩
    exact exp_le_exp.mpr (by linarith [hp.bound z hz, r.inner_pos])

variable {d : ℕ} {C gain : ℝ}

/-- The integer tests on ell^j control both edges of the next window and
the accumulated budget. No comparison of real logarithms is used in choosing j. -/
private lemma shift_bounds {b m ell K U F n i j : ℕ}
    (hb : 0 < b) (hm : 0 < m) (he : 1 < ell) (hF : exp (gain / 2) ≤ F)
    (hj : beginAt ell b m K U F ≤ j) (stage : Stage) (r : Radius) :
    let z := phase n (log ell) i - j * log ell
    (K:ℝ) * exp z ≤ 1/2 ∧
    1 ≤ ((2*ell^j:ℕ):ℝ) * (Batch.mk stage z).left r ∧
    (Batch.mk stage z).right r < (1/(b:ℝ))/m ∧
    exp z * U ≤ exp (-gain / 2) := by
  have he' : 1 < (ell:ℝ) := by exact_mod_cast he
  have hp := one_pos.trans he'
  have ht := (Nat.lt_pow_succ_log_self he
    (max (2*K*ell) (max (4*b*m*ell) (ell*U*F)))).trans_le
      (Nat.pow_le_pow_right (by omega) hj)
  obtain ⟨a,c,d⟩ := (show 2*K*ell < ell^j ∧
    4*b*m*ell < ell^j ∧ ell*U*F < ell^j from by simpa only [max_lt_iff] using ht)
  have ha : 2*(K:ℝ)*ell < (ell:ℝ)^j := by exact_mod_cast a
  have hc : 4*(b:ℝ)*m*ell < (ell:ℝ)^j := by exact_mod_cast c
  have hd : (ell:ℝ)*U*F < (ell:ℝ)^j := by exact_mod_cast d
  let z := phase n (log ell) i - j * log ell
  let t := Batch.mk stage z
  obtain ⟨h₀,h₁⟩ := phase_le n (log_pos he') i
  have l : 1 / (ell:ℝ)^j ≤ exp z := by
    unfold z
    rw [exp_sub,exp_nat_mul,exp_log hp]
    exact div_le_div_of_nonneg_right (one_le_exp h₀) (by positivity)
  have u : exp z ≤ (ell:ℝ) / ell^j := by
    unfold z
    rw [exp_sub,exp_nat_mul,exp_log hp]
    exact div_le_div_of_nonneg_right ((le_log_iff_exp_le hp).mp h₁) (by positivity)
  refine ⟨(mul_le_mul_of_nonneg_left u (Nat.cast_nonneg K)).trans ?_,?_,?_,?_⟩
  · field_simp
    linarith only [ha]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right l (by norm_num : (0:ℝ) ≤ 2)).trans (t.half_scale_le_left r))
      (Nat.cast_nonneg _))
    push_cast
    field_simp
    exact le_rfl
  · refine ((t.right_le r).trans (mul_le_mul_of_nonneg_right u (by norm_num))).trans_lt ?_
    field_simp
    linarith only [hc,show 0 < (b:ℝ)*m*ell by positivity]
  · refine (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg U)).trans ?_
    rw [neg_div,exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans ?_
    field_simp
    linarith only [hd]

private lemma window_ratio {r : Radius} {b : Batch} {x y : ℝ}
    (hx : x ∈ b.window r) (hy : y ∈ b.window r) : x ≤ 2*y := by
  have h : 2*r.outer ≤ log 2 := by
    linarith [r.outer_small,one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  refine hx.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hy.1 (by norm_num : (0:ℝ) ≤ 2)))
  rw [Batch.right, Batch.left]
  calc
    _ ≤ exp (log 2 + (b.center-r.outer)) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)]

/-- Choose one band before the intervening histories.
Only the old budget still affects the position of the next center. -/
public lemma Pool.resume (s : Scale q P)
    {a : History.Roots}
    (hp : Pool (radius P) cap stage hist a.centers) (hcap : 2 * exp cap < 1 / s.b)
    (pos : a.positive)
    {ell F n N : ℕ} (hell : 1 < ell) (hF : exp (gain/2) ≤ F)
    {pick : History.Select} (joint : GridJoint s d n (log ell) pick)
    (hnext : stage.CanBack stage') (hg : 2 ≤ gain)
    (hh : C + gain + 1 ≤ (radius P).inner * a.centers.card / d) :
    StageGrowth (radius P) s (height s d C) hist stage' (9 * exp (-gain / 2))
      ⟨q,s.b,s.m,ell,n,N,F,pick a⟩ := by
  let B := boostBand hp
  obtain ⟨hlen,hB⟩ := hp.boost hnext
  have small : exp cap < 1 / s.b := by linarith [exp_pos cap]
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.m_pos
  intro hist' K fit hmore i size
  let U := chargeCap q s.m s.b hist'.flatten.length K
  let j := pick a (beginAt ell s.b s.m K U F)
  obtain ⟨hj,all⟩ := joint a pos B rfl (beginAt ell s.b s.m K U F)
  have hc := all i
  let z := phase n (log ell) i - j * log ell
  let M := max K (2*ell^j)
  obtain ⟨hbound,hl,hu,hcheap⟩ :=
    shift_bounds (i:=i) (n:=n) s.b_pos s.m_pos hell hF hj stage' (radius P)
  have fitM : Fits (radius P) ([⟨stage',z⟩]::hist') M := by
    intro t ht
    simp only [List.flatten_cons, List.mem_append, List.mem_singleton] at ht
    rcases ht with rfl|ht
    · exact hl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right ..))
        (Batch.left_pos ..).le)
    · exact fit.mono (le_max_left ..) _ ht
  change _ = N + i at size
  change let j' := pick a (beginAt ell s.b s.m K (chargeCap q s.m s.b (N+i) K) F)
         let z' := phase n (log ell) i - j' * log ell
         K * exp z' ≤ 1/2 ∧ Fits (radius P) ([⟨stage',z'⟩]::hist') (max K (2*ell^j')) ∧
           Plan s (height s d C) ([⟨stage',z'⟩]::hist') hist' (9*exp (-gain/2))
  rw [← size]
  refine ⟨hbound,fitM,?_⟩
  have ok (x) (hx : x ∈ (Batch.mk stage' z).window (radius P)) (p) (hp : p ∈ s.core.primes x) :
      s.m < p.val := by
    have hxa := hx.2.trans_lt hu
    have hxp := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
    have hlt := ((lt_div_iff₀ hm).mp hxa).trans_le hxp
    exact_mod_cast (mul_lt_mul_iff_right₀ (Batch.mem_window.mp hx).1).mp hlt
  have hsur : Surplus s (height s d C) hist' [⟨stage', z⟩] B gain (exp z) (exp z) := by
    refine ⟨hg, exp_pos _, exp_pos _, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [List.mem_singleton, forall_eq]
    · exact ⟨le_rfl, le_rfl⟩
    · intro x hx y hy
      refine Finset.disjoint_left.mpr fun p hp hp' => ?_
      have low := (s.regL.subset (s.regL.core_subset (s.core.mem_primes.mp hp))).1
      have high := (hB _ (B.mem_primes.mp hp')).1
      have hxy := mul_le_mul_of_nonneg_right (window_ratio hx hy) (Nat.cast_nonneg p.val)
      rw [mul_assoc] at hxy
      exact hcap.not_ge (low.trans (hxy.trans (mul_le_mul_of_nonneg_left high (by norm_num))))
    · intro t ht
      obtain ⟨b,hb,hb',ht'⟩ := (hB t ht).2
      exact ⟨b,hmore hb,hb',ht'⟩
    · exact fun x hx => ok x hx
    · intro x hx
      apply le_trans _ (hc x hx)
      rw [height,show B.logLength = _ from hlen]
      linarith
  refine (Plan.add K fit hsur).raise ?_
  rw [List.length_singleton, Nat.cast_one, div_self (exp_pos _).ne', mul_one, mul_one]
  unfold U at hcheap
  linarith only [hcheap]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
