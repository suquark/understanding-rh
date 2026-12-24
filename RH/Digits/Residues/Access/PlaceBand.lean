module
public import RH.Digits.Residues.Access.ShiftGate
public import RH.Digits.Residues.Access.FoldHeight

/-! A bound on any complete period pays for a band on one fixed axis.
All inputs are assigned before the new rows are introduced. -/
@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace Classical
namespace ArcCost.Axis


def level (r : PL) (M : ℝ) : PL := M⁻¹ • (r ⊔ 0)

variable {r g ρ : PL} {M A D ε : ℝ}

lemma level_apply (r : PL) (M : ℝ) (P : Plane) : level r M P = max (r P) 0 / M :=
  (div_eq_inv_mul _ _).symm

lemma level_hom (hr : r.Homog) (M : ℝ) : (level r M).Homog := by
  intro t ht p
  rw [level_apply,hr t ht,level_apply,←mul_div_assoc,mul_max_of_nonneg _ _ ht,mul_zero]

lemma level_nn (mp : 0 < M) (r : PL) (P) : 0 ≤ level r M P := by
  rw [level_apply]; exact div_nonneg (le_max_right ..) mp.le

lemma level_id (mp : 0 < M) (r : PL) (P) : M * level r M P = max (r P) 0 := by
  rw [level_apply,mul_div_cancel₀ _ mp.ne']

lemma level_cap (pa : 0 < A) (nn : ∀ p, 0 ≤ ρ p) (cap : ∀ P, r P ≤ A * ρ P)
    (P) : 4 * level r (4*A) P ≤ ρ P := by
  have ub := max_le (cap P) (mul_nonneg pa.le (nn P))
  rw [level_apply,←mul_div_assoc,div_le_iff₀ (by positivity : 0 < 4*A)]
  linarith only [ub]

theorem place (hρ : ρ.Homog) (nn : ∀ p, 0 ≤ ρ p)
    (top : ∀ p, ‖p‖ = 1 → ρ p ≤ 1) (hr : r.Homog) (hg : ∀ p, 0 ≤ g p)
    (mp : 0 < M) (cap : ∀ p, 4 * level r M p ≤ ρ p)
    (ep : 0 < ε) (es : ε ≤ 1)
    (bill : Allowance (bandCost ρ (fun P => max (r P - g P) 0) 1 2) D) :
    ∃ n, Allowance (bandCost (level r M) (fun P => max (r P - lift r g ε n P) 0) 1 2)
       (D+4*ε*(1+2*M)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M/ε) (by norm_num : (1:ℝ)<2)
  have mn := (div_lt_iff₀ ep).mp hn
  let y := level r M
  have yp := level_nn mp r
  have yh := level_hom hr M
  have yt (P) (e : ‖P‖ = 1) : y P ≤ 1 := by
    unfold y; linarith only [cap P,top P e]
  let k := 2*M/ε
  have kp : 0 < k := by unfold k; positivity
  have ke : k*ε = 2*M := div_mul_cancel₀ _ ep.ne'
  let d := (r - lift r g ε n) ⊔ 0
  have dc (P) : d P ≤ M*y P := by
    rw [show y = level r M from rfl,level_id mp]
    exact max_le_max (sub_le_self _ (lift_nn hg n _)) le_rfl
  let J : PL := d ⊓ ((k • ((ρ - PL.const 2) ⊔ 0)) ⊓
      (k • ((PL.const 2 - y) ⊔ 0)))
  have j (P) : J P = min (d P) (min (k*max (ρ P-2) 0) (k*max (2-y P) 0)) := rfl
  have jp (P) : 0 ≤ J P := le_min (le_max_right ..)
    (le_min (mul_nonneg kp.le (le_max_right ..)) (mul_nonneg kp.le (le_max_right ..)))
  have zero (P) (h : ρ P ≤ 2 ∨ 2 ≤ y P) : J P = 0 := by
    refine le_antisymm ?_ (jp P)
    rw [j]
    apply min_le_of_right_le
    rcases h with e|e
    · exact min_le_of_left_le (by rw [max_eq_right (sub_nonpos.mpr e),mul_zero])
    exact min_le_of_right_le (by rw [max_eq_right (sub_nonpos.mpr e),mul_zero])
  have bound (P) : J P ≤ 2*M := by
    rcases le_total 2 (y P) with e|e
    · rw [zero P (.inr e)]; positivity
    rw [j]
    exact min_le_of_left_le ((dc P).trans ((mul_le_mul_of_nonneg_left e mp.le).trans_eq (mul_comm ..)))
  have off (P) (b : ‖P‖ ≤ 1) : J P = 0 := by
    apply zero P; left
    by_cases u : P = 0
    · rw [u,show ρ 0 = 0 by simpa only [zero_smul,zero_mul] using hρ 0 le_rfl 0]
      norm_num
    have t := norm_pos_iff.mpr u
    have p := top (‖P‖⁻¹ • P) (by rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr t), inv_mul_cancel₀ t.ne'])
    rw [hρ _ (inv_nonneg.mpr t.le),inv_mul_le_iff₀ t] at p
    linarith
  have shift := cancel J off jp (show 0 < 2*M by positivity) bound
  have a := (strip hρ nn top (a:=1) le_rfl (b:=2) (by norm_num)).scale ep.le
  have b := (strip hρ nn top (a:=2) (by norm_num) (b:=2+ε) (by linarith)).scale mp.le
  have c := (strip yh yp yt (a:=2-ε) (by linarith) (b:=2) (by linarith)).scale mp.le
  refine ⟨n,((bill.add ((a.add b).add c)).add shift).mono
      (by ring_nf; exact le_rfl) |>.weaken ?_⟩
  intro P
  have z (e : ρ P ≤ 1 ∨ 1 ≤ y P) : J ((2:ℝ) • P) = 0 := by
    apply zero
    rcases e with e|e
    · left; rw [hρ _ (by norm_num)]; linarith
    right; rw [yh _ (by norm_num)]; linarith
  have t : (2:ℝ)⁻¹*J ((2:ℝ) • P) ≤ d P := by
    rcases le_total 1 (y P) with e|e
    · rw [z (.inr e),mul_zero]; exact le_max_right ..
    have small : r P ≤ 2^n*ε := by
      have l : r P ≤ M*y P := by rw [show y = level r M from rfl,level_id mp]; exact le_max_left ..
      linarith only [l,mul_le_mul_of_nonneg_left e mp.le,mn]
    rw [j]
    refine (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num : (0:ℝ) ≤ 2⁻¹)).trans ?_
    exact halve hr hg n P small
  have hz (e : ρ P ≤ 1 ∨ 1 ≤ y P) : (2:ℝ)⁻¹*J ((2:ℝ) • P) ≤ 0 := by
    rw [z e,mul_zero]
  have ok := gate mp ep kp ke (nn P) (yp P) (cap P)
    (lift_loss (r:=r) (g:=g) ep n P) (le_max_right ..) (le_max_right ..) (dc P) t hz
  simp only [bandCost,indicator,mem_preimage,mem_Icc]
  exact ok

end ArcCost.Axis
end
