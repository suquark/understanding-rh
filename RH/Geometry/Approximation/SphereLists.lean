module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.SphereEstimate

/-! The two lists are fixed before the evaluation point. A negative
coefficient exchanges the two lists. -/
@[expose] public noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
open BoseMeasure Finset
namespace SphereGrid

def Signed (g : Plane → ℝ) : Prop :=
  ∃ p n : PL, IsSum p ∧ IsSum n ∧ ∀ P, g P = p P - n P

namespace Signed
variable {g h : Plane → ℝ}

lemma zero : Signed (fun _ => 0) := ⟨0,0,.zero,.zero,by simp⟩

lemma add (u : Signed g) (v : Signed h) : Signed (fun P => g P + h P) := by
  obtain ⟨p,n,a,b,c⟩ := u
  obtain ⟨r,s,d,e,f⟩ := v
  exact ⟨p+r,n+s,a.add d,b.add e,fun P => by simp only [c,f,PL.add_apply];ring⟩

lemma mul (u : Signed g) (t : ℝ) : Signed (fun P => t*g P) := by
  obtain ⟨p,n,a,b,c⟩ := u
  rcases le_total 0 t with k|k
  · exact ⟨t • p,t • n,a.smul k,b.smul k,fun P => by simp only [c,mul_sub,PL.smul_apply]⟩
  exact ⟨(-t) • n,(-t) • p,b.smul (neg_nonneg.mpr k),a.smul (neg_nonneg.mpr k),
    fun P => by simp only [c,PL.smul_apply]; ring⟩

lemma sum {I : Type} {f : I → Plane → ℝ} (s : Finset I) (h : ∀ i, Signed (f i)) :
    Signed (fun P => ∑ i ∈ s, f i P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

end Signed

lemma Signed.average {f : ℕ → Plane → ℝ} (h : ∀ i, Signed (f i)) (n : ℕ) :
    Signed (fun P => av n fun i => f i P) :=
  (Signed.sum (range n) h).mul _

lemma Signed.displaced {a : ℝ} (ha : 0 < a) (j : ℝ) (Y v : Plane) :
    Signed (fun P => SphereGrid.displaced a j Y P v) := by
  let b := ⟪Y,v⟫+j
  by_cases lt : |b| < a
  · simpa only [funext (show ∀ P, SphereGrid.displaced a j Y P v = 0 from
      fun P => by rw [SphereGrid.displaced,gate,ite_eq_left lt])] using Signed.zero
  let z : Pair := ⟨if 0 ≤ b then v else -v, -|b|⟩
  refine ⟨z.pl⁺,0,.hinge ?_,.zero,fun P => ?_⟩
  · exact neg_neg_of_pos (ha.trans_le (not_lt.mp lt))
  have ne : ¬ |⟪Y,v⟫+j| < a := lt
  simp only [SphereGrid.displaced,gate,ite_eq_right ne,z,b,posPart_def]
  split <;> simp [real_inner_comm P v,sub_eq_add_neg]

lemma Signed.trial {a : ℝ} (ha : 0 < a) (d : ℝ) (Y : Plane) (n : ℕ) :
    Signed (fun P => table n (SphereGrid.trial a d Y P)) := by
  have term (v : Plane) : Signed (fun P => SphereGrid.trial a d Y P v) := by
    have one := fun j => Signed.displaced ha j Y v
    simpa only [SphereGrid.trial,sub_eq_add_neg,neg_mul,one_mul] using
      (((one d).mul 4).add ((one 0).mul (-3))).add ((one (2*d)).mul (-1))
  exact Signed.average (f:=fun i P => av n fun j => SphereGrid.trial a d Y P (node n i j))
    (fun i => Signed.average (f:=fun j P => SphereGrid.trial a d Y P (node n i j))
      (fun _ => term _) n) n

lemma sampled_zero {a : ℝ} {n : ℕ} (hn : 0 < n) (d : ℝ) (Y P : Plane) (h : ‖P‖ ≤ a) :
    table n (trial a d Y P) = 0 := by
  have z (i j : ℕ) : trial a d Y P (node n i j) = 0 := by
    simp only [trial, small_gate (node_bounds hn i j).1 h Y,mul_zero,sub_zero]
  simp [table,av,z]

lemma log_cap {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    potential t x ≤ log (1+t/x) := by
  have y := div_pos hx ht
  have e : exp (-(x/t)) ≤ (1+x/t)⁻¹ := by
    rw [exp_neg]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (by simpa [add_comm] using add_one_le_exp (x/t))
  have h : (1+t/x)⁻¹ ≤ 1-exp (-(x/t)) := by
    rw [show (1+t/x)⁻¹ = 1-(1+x/t)⁻¹ by field_simp;ring]
    gcongr
  have b := log_le_log (by positivity) h
  rw [log_inv] at b
  unfold potential;linarith

lemma small_scale {t C ε d : ℝ} (ht : 0 < t) (hc : 0 < C) (he : 0 < ε) (hd : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ d ∧ C*a*(4*potential t (a/4)) ≤ ε := by
  let a := min (min 1 d) (ε^2 / (64*C^2*(1+4*t)))
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  refine ⟨a,ha,h₁,(min_le_left ..).trans (min_le_right ..),?_⟩
  let x := 1+t/(a/4)
  have hx : 0 < x := by unfold x; positivity
  have w : potential t (a/4) ≤ 2*√x := by
    have b := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
    rw [log_sqrt hx.le] at b
    exact (log_cap ht (by positivity : 0 < a/4)).trans (by change log x ≤ _; linarith only [b])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ C*a)).trans ?_
  apply le_of_sq_le_sq _ he.le
  have b := (le_div_iff₀ (show 0 < 64*C^2*(1+4*t) by positivity)).mp
    (show a ≤ ε^2/(64*C^2*(1+4*t)) from min_le_right ..)
  calc
    _ = 64*C^2*a*(a+4*t) := by
      rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt hx.le]
      unfold x;field_simp;ring
    _ ≤ 64*C^2*a*(1+4*t) := by gcongr
    _ ≤ ε^2 := by linarith only [b]


end SphereGrid
end
