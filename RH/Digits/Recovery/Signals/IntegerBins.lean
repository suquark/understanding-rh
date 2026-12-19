module
public import RH.Digits.Recovery.Signals.EqualBins

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open Resonance
@[expose] public section

variable {q : ℕ} {p : Params q} {b d : ℕ}

theorem integer_count (e : (b:ℝ) = p.B) : 2*b^380 = p.count := by
  rw [p.count_eq,Params.U,Params.wf,← e,div_inv_eq_mul,mul_assoc,← pow_add]
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_pow, ← Nat.cast_mul, Nat.ceil_natCast]

private theorem step (e : (b:ℝ) = p.B) : p.mesh = ((b:ℝ)^250)⁻¹ := by
  have hb : 0 < (b:ℝ) := e.symm ▸ p.B_pos
  rw [Params.mesh,Params.U,← e,← integer_count e]
  push_cast
  rw [show (b:ℝ)^380 = (b:ℝ)^130*(b:ℝ)^250 by rw [← pow_add]]
  field_simp

private theorem at_cut (e : (b:ℝ) = p.B) (j : Fin (p.count+1)) :
    p.fan.cut j = p.mesh * ((j:ℝ) - (b:ℝ)^380) := by
  change -p.U + p.mesh * (j:ℝ) = _
  rw [mul_sub, neg_add_eq_sub]
  have hb : 0 < (b:ℝ) := e.symm ▸ p.B_pos
  congr 1
  rw [Params.U,← e, step e,show (b:ℝ)^380 = (b:ℝ)^130*(b:ℝ)^250 by rw [← pow_add]]
  field_simp

private theorem gap (e : (b:ℝ) = p.B) : p.g = p.mesh * (b:ℝ)^50 := by
  have hb : 0 < (b:ℝ) := e.symm ▸ p.B_pos
  rw [Params.g,← e,step e,show (b:ℝ)^250 = (b:ℝ)^200*(b:ℝ)^50 by rw [← pow_add]]
  field_simp

theorem left_integer (e : (b:ℝ) = p.B) (i : Fin p.count) :
    i.val+1+b^50 ≤ b^380 ↔ Params.Bin.AcceptX (p:=p) (.mid i) := by
  change _ ↔ True ∧ p.fan.cut i.succ ≤ -p.g
  rw [true_and,at_cut e,gap e,← mul_neg,mul_le_mul_iff_right₀ p.mesh_pos,
    ← Nat.cast_le (α:=ℝ),Fin.val_succ]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem right_integer (e : (b:ℝ) = p.B) (i : Fin p.count) :
    b^380+b^50 ≤ i.val ↔ Params.Bin.AcceptY (p:=p) (.mid i) := by
  change _ ↔ True ∧ p.g ≤ p.fan.cut i.castSucc
  rw [true_and,at_cut e,gap e,mul_le_mul_iff_right₀ p.mesh_pos,
    ← Nat.cast_le (α:=ℝ),Fin.val_castSucc]
  push_cast
  constructor <;> intro h <;> linarith only [h]

private lemma band (hd : 2 ≤ d) (hd' : d ≤ p.k) :
    0 ≤ 1/(d:ℝ)-p.chi ∧ 1/(d:ℝ)+p.chi ≤ 1 := by
  have two : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have less : (d:ℝ) ≤ p.B := (Nat.cast_le.mpr hd').trans p.k_le
  have large := less.trans
    (le_self_pow₀ (show 1 ≤ p.B by linarith only [two, less]) (by decide : 12 ≠ 0))
  have hc : p.chi ≤ 1/(d:ℝ) := by
    rw [Params.chi, ← one_div]
    exact one_div_le_one_div_of_le (by linarith only [two]) large
  have half := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) two
  constructor <;> linarith

private theorem normalized (hd : 2 ≤ d) (hd' : d ≤ p.k) {x y w : p.Bin}
    (hw : w.reg) :
    x.Retain y w d ↔ x.AcceptX ∧ y.AcceptY ∧
      |(y.lo-w.lo) - 1/(d:ℝ)*(y.lo-x.lo)| ≤ p.mesh + p.chi*(y.lo-x.lo) := by
  have length {i : p.Bin} (hi : i.reg) : i.hi = i.lo + p.mesh := by
    rw [← hi.length]; ring
  unfold Params.Bin.Retain
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  have xy : x.lo+p.mesh < y.lo := by
    rw [← length hx.1]
    linarith only [hx.2,hy.2,p.g_pos]
  obtain ⟨zero,one⟩ := band hd hd'
  rw [and_iff_right hw, Params.Bin.I, Params.Bin.I, Params.Bin.I, length hx.1,
    length hy.1,length hw]
  exact equal_bins p.mesh_pos xy zero one p.chi_pos.le

private lemma clear_scale {D A u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |A-1/u*D| ≤ 1 + v⁻¹*D ↔ v * |u*A-D| ≤ u*(v+D) := by
  have left : (v*u) * |A-1/u*D| = v * |u*A-D| := by
    rw [mul_assoc, show u*A-D = u*(A-1/u*D) by field_simp, abs_mul, abs_of_pos hu]
  have right : (v*u) * (1+v⁻¹*D) = u*(v+D) := by field_simp
  rw [← mul_le_mul_iff_right₀ (mul_pos hv hu), left, right]

def inside (b d i j k : ℕ) : Prop :=
  (b:ℤ)^12 * |(d:ℤ)*((j:ℤ)-k)-((j:ℤ)-i)| ≤ (d:ℤ)*((b:ℤ)^12+((j:ℤ)-i))

theorem integer_gate (e : (b:ℝ) = p.B) (hd : 2 ≤ d) (hd' : d ≤ p.k)
    (i j k : Fin p.count) :
    Params.Bin.Retain (p:=p) (.mid i) (.mid j) (.mid k) d ↔
      i.val+1+b^50 ≤ b^380 ∧ b^380+b^50 ≤ j.val ∧ inside b d i j k := by
  let z (i : Fin p.count) : p.Bin := .mid i
  have start (a : Fin p.count) : (z a).lo = p.mesh * ((a:ℝ)-(b:ℝ)^380) :=
    at_cut e a.castSucc
  have dist (a c : Fin p.count) : (z a).lo - (z c).lo = p.mesh * ((a:ℝ)-(c:ℝ)) := by
    rw [start,start]; ring
  change Params.Bin.Retain (p:=p) (z i) (z j) (z k) d ↔ _
  erw [normalized (x:=z i) (y:=z j) hd hd' (show (z k).reg from trivial),
    left_integer e i,right_integer e j]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [dist,dist, mul_left_comm (1/(d:ℝ)),← mul_sub,abs_mul,abs_of_pos p.mesh_pos,
    mul_left_comm p.chi,← mul_one_add,mul_le_mul_iff_right₀ p.mesh_pos]
  have dh : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have bh : 0 < (b:ℝ) := e.symm ▸ p.B_pos
  rw [Params.chi,← e,clear_scale dh (pow_pos bh 12),inside,← Int.cast_le (R:=ℝ)]
  push_cast
  rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
