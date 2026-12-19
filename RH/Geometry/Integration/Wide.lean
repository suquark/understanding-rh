module
public import RH.Geometry.Integration.Cells
public import RH.Bounds.PrimePowers.Low.Net

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes Activation.LowSensors
namespace ArcCost

lemma Allowance.sum {I : Type} (s : Finset I) (g : I → Plane → ℝ) (f : I → ℝ)
    (h : ∀ i ∈ s, Allowance (g i) (f i)) :
    Allowance (fun P => ∑ i ∈ s, g i P) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Allowance.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem widen (r : Resolution) (B : Band) {C : Cell} {u v m : ℝ} (hv : 0 < v)
    (hu : 0 ≤ u) (h : circle (fun x => excess C u (point 1 x)) m) :
    ∃ g : Plane → ℝ, (∀ x, 0 ≤ g x) ∧
      Allowance g ((B.logLength + B.card * (6*r.η))*m) ∧
      ∀ (j : r.Index B) (x : Plane), 0 ≤ (r.tent hv j).W (x 0) → excess C u x ≤ g x := by
  let cost (I : ℝ × ℝ) := (log I.2 - log I.1 + 6*r.η)*m
  let F (I : ℝ × ℝ) := term C u (exp (log I.1 - 3*r.η)) (exp (log I.2 + 3*r.η))
  have key (I) (hI : I ∈ B.intervals) : Allowance (F I) (cost I) := by
    have e : exp (log I.1 - 3*r.η) ≤ exp (log I.2 + 3*r.η) :=
      exp_le_exp.mpr (by linarith [log_le_log (B.pos I hI) (B.lt I hI).le, r.pos])
    apply (cell_shell hu h (exp_pos _) e).mono
    rw [log_exp,log_exp];unfold cost;exact le_of_eq (by ring)
  have hn (P : Plane) (I) (_ : I ∈ B.intervals) : 0 ≤ F I P := by
    unfold F term;split
    · exact le_max_right ..
    · exact le_rfl
  refine ⟨fun x => ∑ I ∈ B.intervals, F I x,fun x => Finset.sum_nonneg (hn x),?_,?_⟩
  · apply (Allowance.sum _ F cost key).mono
    simp only [cost,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [mul_assoc (_:ℝ) 6]; exact le_rfl
  · intro j x hx
    obtain ⟨hs,y,hy,hd⟩ := r.support hv j hx
    obtain ⟨I,hI,hlo,hhi⟩ := B.mem_carrier.mp hy
    have hm : exp (log I.1 - 3*r.η) ≤ x 0 ∧ x 0 ≤ exp (log I.2 + 3*r.η) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hd
      exact ⟨(le_log_iff_exp_le hs).mp (by linarith [log_le_log (B.pos I hI) hlo]),
        (log_le_iff_le_exp hs).mp (by linarith [log_le_log (B.pos_of_mem hy) hhi])⟩
    exact le_trans (show excess C u x ≤ F I x by unfold F term;rw [ite_eq_left hm])
      (Finset.single_le_sum (hn x) hI)
end ArcCost
