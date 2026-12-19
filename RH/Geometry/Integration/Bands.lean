module
public import RH.Geometry.Integration.Budget

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace ArcCost

def inside (g : Plane → ℝ) (R : ℝ) (P : Plane) := if ‖P‖ ≤ R then g P else 0

namespace Budget

variable {g : Plane → ℝ} {f : ℝ → ℝ} {a b m v M : ℝ}

theorem disk (h : ∀ r, 0 < r → r ≤ a →
    ∀ x ∈ Ioo (0:ℝ) (2*π), g (point r x) ≤ 0) : Budget (inside g a) 0 := by
  refine ⟨_,Response.zero cap,fun r hr => ⟨_,circle.zero,?_⟩⟩
  intro x hx
  simp only [inside,point_norm,abs_of_pos hr]
  split
  · exact h r hr (by assumption) x hx
  · exact le_rfl

theorem layer (u : Budget (inside g a) v) (ha : 0 < a) (hb : a < b)
    (j : circle f m) (h : ∀ r, a < r → r ≤ b →
      ∀ x ∈ Ioo (0:ℝ) (2*π), g (point r x) ≤ f x) :
    Budget (inside g b) (v + m*(1/a-1/b)) := by
  obtain ⟨_,p,k⟩ := u
  refine ⟨_,p.add (((Response.stair ha).sub (Response.stair (ha.trans hb))).scale m),?_⟩
  intro r hr
  obtain ⟨F,e,c⟩ := k r hr
  simp only [inside,point_norm,abs_of_pos hr] at c ⊢
  rcases le_or_gt r a with l|l
  · simp only [l,l.trans hb.le,jump,ite_eq_right l.not_gt,ite_eq_right (l.trans hb.le).not_gt,
      ite_true,sub_self,mul_zero,add_zero] at c ⊢
    exact ⟨_,e,c⟩
  rcases le_or_gt r b with y|y
  · simp only [jump,ite_eq_left l,ite_eq_right y.not_gt,ite_true,y,
      ite_eq_right l.not_ge,sub_zero,mul_one] at c ⊢
    exact ⟨_,e.add j,fun x hx => (h r l y x hx).trans (le_add_of_nonneg_left (c x hx))⟩
  · simp only [jump,ite_eq_left l,ite_eq_left y,ite_eq_right y.not_ge,
      ite_eq_right l.not_ge,sub_self,mul_zero,add_zero] at c ⊢
    exact ⟨_,e,c⟩

theorem beyond (u : Budget (inside g a) v) (ha : 0 < a)
    (hm : ∀ P, g P ≤ M) : Budget g (v + (π*M)*(1/a)) := by
  obtain ⟨_,p,k⟩ := u
  refine ⟨_,p.add ((Response.stair ha).scale (π*M)),?_⟩
  intro r hr
  obtain ⟨F,e,c⟩ := k r hr
  simp only [inside,point_norm,abs_of_pos hr] at c
  rcases le_or_gt r a with l|l
  · simp only [jump,ite_eq_right l.not_gt,mul_zero,add_zero,ite_eq_left l] at c ⊢
    exact ⟨_,e,c⟩
  · simp only [jump,ite_eq_left l,ite_eq_right l.not_ge,mul_one] at c ⊢
    exact ⟨_,e.add (circle.const M),fun x hx => (hm _).trans (le_add_of_nonneg_left (c x hx))⟩
end Budget

def window (V : ℕ → ℝ) (k n : ℕ) := ∑ j ∈ Finset.range (k+1), V (n-j)

lemma window_step (V : ℕ → ℝ) (k n : ℕ) :
    window V k (n+1) = window V k n + (V (n+1) - V (n-k)) := by
  unfold window
  rw [Finset.sum_range_succ',Finset.sum_range_succ]
  simp only [Nat.add_sub_add_right,Nat.sub_zero]
  ring
end ArcCost
