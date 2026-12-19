module
public import RH.Geometry.Integration.Bands

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace ArcCost

theorem ratio {a b d : ℝ} {k : ℕ} (ha : 0 < a) (hb : a ≤ b) (hd : 0 < d)
    (hk : (log (b/a)+d)*(log (b/a)+1)/d < k) :
    let q := 1 + (log (b/a)+d)/k
    1 < q ∧ b ≤ a*q^k ∧ (q-1)*(k+1) ≤ log (b/a) + 2*d := by
  let L := log (b/a)
  have hL : 0 ≤ L := log_nonneg ((one_le_div ha).mpr hb)
  have kp : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have dk : (L+d)/k * (L+1) < d := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ kp,mul_comm d]
    exact (div_lt_iff₀ hd).mp hk
  let q := 1 + (L+d)/k
  have e : 1 < q := lt_add_of_pos_right _ (by positivity)
  have hp : 0 < q := zero_lt_one.trans e
  have r : (q-1)*k = L+d := by
    rw [show q = 1 + (L+d)/k from rfl,add_sub_cancel_left,div_mul_cancel₀ _ kp.ne']
  refine ⟨e,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ ha,← log_le_log_iff (div_pos (ha.trans_le hb) ha) (pow_pos hp k),log_pow]
    have x : (q-1)/q ≤ log q := by
      have i := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at i
      rw [sub_div,div_self hp.ne',one_div]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left x kp.le)
    rw [← mul_div_assoc,mul_comm _ (q-1),r,le_div_iff₀ hp]
    change L * (1 + (L+d)/k) ≤ L+d
    nlinarith [show 0 < (L+d)/k by positivity]
  · change (q-1)*((k:ℝ)+1) ≤ L+2*d
    rw [mul_add,r,mul_one]
    have j : q - 1 = (L+d)/k := by unfold q; ring
    rw [j]
    nlinarith [show 0 < (L+d)/k by positivity]

lemma tail_bound {M q d a : ℝ} {N : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hq : 1 < q) (hN : (π*M/(d*a))/(q-1) < N) : π*M*(1/(a*q^N)) ≤ d := by
  have hp : 0 < q-1 := sub_pos.mpr hq
  have l : π*M/(d*a) ≤ q^N := by
    have e := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) N
    rw [add_sub_cancel] at e
    exact ((div_lt_iff₀ hp).mp hN).le.trans (by linarith only [e])
  have h := (div_le_iff₀ (by positivity : 0 < d*a)).mp l
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (mul_pos ha (pow_pos (zero_lt_one.trans hq) _))]
  linarith only [h]

end ArcCost
