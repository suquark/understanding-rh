module
public import RH.Geometry.Integration.Upper
public import RH.Geometry.Integration.Cancel
import Mathlib.Tactic.Linarith

/-! Cut off a price just inside a band. The two cutoff errors are paid
by thin layers. The other two terms have opposite prices under doubling. -/
@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped RealInnerProductSpace Classical
namespace ArcCost.Axis

variable {ρ : PL} {a b ε M : ℝ}

lemma strip (h : ρ.Homog) (pos : ∀ P, 0 ≤ ρ P)
    (top : ∀ P, ‖P‖ = 1 → ρ P ≤ 1) (ha : 1 ≤ a) (ab : a ≤ b) :
    Allowance (bandCost ρ ρ a b) (4 * (b-a)) := by
  obtain ⟨_,hc⟩ := (Pieces.pl ρ).admits
  have ring := (show ∃ m, Annulus ρ ρ m from
    ⟨_,Pieces.pl ρ,Pieces.pl ρ,hc,pos,fun r hr => h r hr.le,fun r hr => h r hr.le,top⟩)
  obtain ⟨m,s⟩ := ring
  have ap := zero_lt_one.trans_le ha
  have mp : m ≤ 4 := by
    have e := circle.compare s.circle (circle.const 1) (fun x _ => top _ (point_one x))
    simpa using e.trans (by simpa using pi_le_four : π*1 ≤ 4)
  refine (s.upper ap ab (fun X l => l)).mono ?_
  rw [←log_div (ap.trans_le ab).ne' ap.ne',mul_comm]
  apply mul_le_mul mp _ (log_nonneg ((one_le_div ap).mpr ab)) (by norm_num)
  refine (log_le_sub_one_of_pos (div_pos (ap.trans_le ab) ap)).trans ?_
  rw [div_sub_one ap.ne']
  exact div_le_self (sub_nonneg.mpr ab) ha

lemma cancel (f : PL) (off : ∀ P, ‖P‖ ≤ 1 → f P = 0) (pos : ∀ P, 0 ≤ f P)
    (mp : 0 < M) (cap : ∀ P, f P ≤ M) :
    Allowance (fun P => f P + -((2:ℝ)⁻¹ * f ((2:ℝ) • P))) 0 := by
  obtain ⟨K,p⟩ := Pairing.of_pl (g:=fun P => (2:ℝ)⁻¹ * f ((2:ℝ) • P)) f
    (by norm_num : (0:ℝ) < 2⁻¹) mp.le off pos cap id (fun e => e) (fun r x => by
      rw [id,div_inv_eq_mul,point_mul (r*2),mul_comm r, mul_smul, ← point_mul])
  intro w hw
  obtain ⟨u,v,a,b,fee⟩ := p.balance hw
  exact ⟨_,a.add b,fee⟩

/-- r⁺ = My. The two conditions y ∈ [1,2] and 2y < 2 do not overlap,
so a target charge and a transferred charge never add at the same point. -/
theorem gate {x y d s t k : ℝ} (mp : 0 < M) (ep : 0 < ε)
    (kp : 0 < k) (ke : k*ε = 2*M) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (le : 4*y ≤ x) (sd : d ≤ s + ε) (dp : 0 ≤ d) (sp : 0 ≤ s) (cap : d ≤ M*y)
    (td : t ≤ d) (tz : x ≤ 1 ∨ 1 ≤ y → t ≤ 0) :
    (if 1 ≤ y ∧ y ≤ 2 then d else 0) ≤
      (if 1 ≤ x ∧ x ≤ 2 then s else 0) +
      (ε * (if 1 ≤ x ∧ x ≤ 2 then x else 0) +
       M * (if 2 ≤ x ∧ x ≤ 2+ε then x else 0) +
       M * (if 2-ε ≤ y ∧ y ≤ 2 then y else 0)) +
      (min d (min (k*max (x-2) 0) (k*max (2-y) 0)) + -t) := by
  have target : (if 1 ≤ y ∧ y ≤ 2 then d else 0) + t ≤ d := by
    split
    · next hy => exact add_le_of_nonpos_right (tz (.inr hy.1))
    simpa using td
  have nn (e : Prop) [Decidable e] (a : ℝ) (h : 0 ≤ a) : 0 ≤ if e then a else 0 :=
    by split <;> first | exact h | exact le_rfl
  have a := nn (1 ≤ x ∧ x ≤ 2) s sp
  have b := mul_nonneg ep.le (nn (1 ≤ x ∧ x ≤ 2) x xn)
  have c := mul_nonneg mp.le (nn (2 ≤ x ∧ x ≤ 2+ε) x xn)
  have u := mul_nonneg mp.le (nn (2-ε ≤ y ∧ y ≤ 2) y yn)
  have z : 0 ≤ min d (min (k*max (x-2) 0) (k*max (2-y) 0)) :=
    le_min dp (le_min (mul_nonneg kp.le (le_max_right ..))
      (mul_nonneg kp.le (le_max_right ..)))
  rcases le_or_gt x 1 with l|l
  · rw [ite_eq_right (show ¬ (1 ≤ y ∧ y ≤ 2) by rintro ⟨e,_⟩; linarith)]
    linarith only [a,b,c,u,z,tz (.inl l)]
  rcases le_or_gt x 2 with h|h
  · have q : 1 ≤ x ∧ x ≤ 2 := ⟨l.le,h⟩
    rw [ite_eq_left q,ite_eq_left q]
    linarith only [c,u,sd,target,z,le_mul_of_one_le_right ep.le l.le]
  rcases le_or_gt x (2+ε) with m|m
  · rw [ite_eq_left (show 2 ≤ x ∧ x ≤ 2+ε from ⟨h.le,m⟩)]
    linarith only [a,b,u,z,cap,target,mul_le_mul_of_nonneg_left (by linarith only [le,yn] : y ≤ x) mp.le]
  rcases lt_or_ge 2 y with r|r
  · rw [ite_eq_right (show ¬(1 ≤ y ∧ y ≤ 2) from fun i => r.not_ge i.2)]
    linarith only [a,b,c,u,z,tz (.inr (by linarith only [r]))]
  rcases le_or_gt (2-ε) y with r'|r'
  · rw [ite_eq_left (show 2-ε ≤ y ∧ y ≤ 2 from ⟨r',r⟩)]
    linarith only [a,b,c,cap,target,z]
  have bound := cap.trans (mul_le_mul_of_nonneg_left r mp.le)
  have e (w : ℝ) (ew : ε ≤ w) : d ≤ k*max w 0 := by
    linarith only [mul_le_mul_of_nonneg_left (le_max_of_le_left ew : ε ≤ max w 0) kp.le,bound,ke]
  rw [min_eq_left (le_min (e _ (by linarith only [m])) (e _ (by linarith only [r'])))]
  linarith only [target,a,b,c,u]

end ArcCost.Axis
end
