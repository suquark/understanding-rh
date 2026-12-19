import RH.Geometry.Reflection.Rows.Chord
import RH.Geometry.Reflection.Geometry.CapacityVertical
import RH.Geometry.Reflection.Geometry.CapacityCone
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Capacity
namespace Vertical
variable {X : Type} [DecidableEq X]

variable {d : Distance X} {w : Finset X → ℝ}
    {S : Finset Plane} {R : Finset (Finset Plane)}
    {M : ℝ} {f : Plane → X} {o : X}

lemma Sample.pair (s : Sample d w f o S R M) (h : Good d w)
    (x y : Plane) (xy : ({x,y} : Finset Plane) ∈ R) :
    d (f x) (f y) = dist x y := by
  simpa only [Finset.image_insert, Finset.image_singleton,h.pair,Flat.Cap.width_pair]
    using s.areas _ xy

lemma Sample.increment (s : Sample d w f o S R M) {a b c : Plane}
    (hF : arm S a b c ⊆ R)
    (h : Flat.width {c,a,b} - Flat.width {a,b} =
        Flat.width (insert c ({a,b} ∪ S)) - Flat.width ({a,b} ∪ S)) :
    inc w (f c) {f a,f b} = inc w (f c) ({f a,f b} ∪ S.image f) := by
  have u := s.areas {c,a,b} (hF (by simp [arm]))
  have l := s.areas {a,b} (hF (by simp [arm]))
  have m := s.areas (insert c ({a,b} ∪ S)) (hF (by simp [arm]))
  have n := s.areas ({a,b} ∪ S) (hF (by simp [arm]))
  simp only [Finset.image_insert,Finset.image_union,Finset.image_singleton] at u l m n
  exact (congrArg₂ (· - ·) u l).trans (h.trans (congrArg₂ (· - ·) m n).symm)

/-- Add the second differences on both sides of the centre. No comparison
of two unknown real prices or choice of a maximizing site is needed. -/
lemma endpoints (g : ℤ → ℝ) {n : ℕ} {A : ℝ}
    (step : ∀ i : ℤ, -(n:ℤ) < i → i < (n:ℤ) →
      2*g i + 2*A ≤ g (i+1) + g (i-1)) :
    2*g 0 + 2*A*(n:ℝ)^2 ≤ g n + g (-(n:ℤ)) := by
  let w (i : ℤ) := g i + g (-i) - 2*A*(i:ℝ)^2
  have inc (j : ℕ) (hj : j < n) : w j ≤ w (j+1) := by
    induction j with
    | zero =>
      have h := step 0 (by omega) (by omega)
      norm_num [w] at h ⊢
      linarith
    | succ k ih =>
      let i : ℤ := (k:ℤ)+1
      have a := step i (by unfold i; omega) (by unfold i; omega)
      have b := step (-i) (by unfold i; omega) (by unfold i; omega)
      have c := ih (by omega)
      rw [show -i+1 = -(i-1) by ring,show -i-1 = -(i+1) by ring] at b
      have base : w (i-1) ≤ w i := by rw [show i-1 = (k:ℤ) by unfold i; ring]; exact c
      rw [Nat.cast_succ]
      change w i ≤ w (i+1)
      simp only [w,Int.cast_add,Int.cast_sub,Int.cast_one] at base ⊢
      linarith only [base,a,b]
  have climb (j : ℕ) (hj : j ≤ n) : w 0 ≤ w j := by
    induction j with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ]; exact (ih (by omega)).trans (inc k hj)
  have last := climb n le_rfl
  simp only [w,Int.cast_natCast,neg_zero,Int.cast_zero] at last
  linarith only [last]

set_option maxHeartbeats 900000 in
lemma vertical (ok : Good d w) (s : Sample d w f o S R M)
    {r t δ ε e : ℝ} (hr : 0 < r) (cap : r ≤ 1/8) (ht : 0 < t) (tr : t ≤ r)
    (gap : M + 8*r = 1) (fee : e ≤ r*t) (cat : Tested d t e)
    (a : Plane) (sz : ‖a‖ ≤ 2*r) (sub : row S a δ t ε ⊆ R) :
    d o (f (a + t • tip)) ^ 2 + 3*(r*t) ≤ d o (f a) ^ 2 := by
  have u := s.pair ok a (a+tip) (sub (by simp [row]))
  rw [dist_self_add_right,norm_tip] at u
  have v := s.pair ok (a+t • tip) a (sub (by simp [row]))
  rw [ok.metric.comm,dist_self_add_left,norm_smul,norm_tip,Real.norm_eq_abs,
    abs_of_pos ht,mul_one] at v
  have b := s.pair ok (a+t • tip) (a+tip) (sub (by simp [row]))
  have z : t • tip - tip = -((1-t) • tip) := by rw [sub_smul,one_smul,neg_sub]
  rw [dist_add_left,dist_eq_norm,z,norm_neg,norm_smul,norm_tip,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ 1-t),mul_one] at b
  refine ok.drop hr cap ht tr fee cat u ⟨by rw [u,v,mul_one],by rw [u,b,mul_one]⟩ ?_
  have bound := s.pair ok tip (a+tip) (sub (by simp [row]))
  rw [add_comm a tip,dist_self_add_right,add_comm tip a] at bound
  linarith only [ok.metric.triangle o (f tip) (f (a+tip)),bound,sz,s.goal,gap]

set_option maxHeartbeats 1200000 in
lemma step (ok : Good d w) (s : Sample d w f o S R M)
    (hs : S.Nonempty) {r δ ε t v e : ℝ} (frac : t = δ*ε)
    (v₀ : 0 < v) (small : 8*v ≤ r*t) (fee : 2*e ≤ v*(r*t))
    (cat : Tested d v e)
    (i : ℤ) (sub : row S (basePoint r δ i) δ t ε ⊆ R)
    (strip : ∀ u : ℝ, |u| = 1 →
      let a := basePoint r δ i
      let b := a + δ • !₂[2*u,0]
      let c := a + δ • !₂[u,ε]
      Flat.width {c,a,b} - Flat.width {a,b} =
        Flat.width (insert c ({a,b} ∪ S)) - Flat.width ({a,b} ∪ S))
    (bound : d o (f (basePoint r δ i)) ≤ 2)
    (z : X) (mid : Between d (f (basePoint r δ i)) o z v) :
    let a := basePoint r δ
    2*d o (f (a i))^2 ≤ d o (f (a (i+1) + t • tip))^2 +
      d o (f (a (i-1) + t • tip))^2 + 2*(r*t) := by
  intro a
  let b (s : ℝ) := a i + δ • !₂[2*s,0]
  let c (s : ℝ) := a i + δ • !₂[s,ε]
  have cp : c 1 = a (i+1) + t • tip := by
    ext j;fin_cases j <;> simp [c,a,basePoint,tip,frac]; ring
  have cm : c (-1) = a (i-1) + t • tip := by
    ext j;fin_cases j <;> simp [c,a,basePoint,tip,frac]; ring
  have right : arm S (a i) (b 1) (c 1) ⊆ R :=
    Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) sub
  have left : arm S (a i) (b (-1)) (c (-1)) ⊆ R :=
    Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right) sub
  have opp : dist (b 1) (b (-1)) = dist (a i) (b 1) + dist (a i) (b (-1)) := by
    simp only [b,dist_add_left,dist_self_add_right]
    have key : (!₂[2 * (-1), 0] : Plane) = -!₂[2 * 1, 0] := by
      ext j;fin_cases j <;>simp
    rw [key,smul_neg,norm_neg,dist_eq_norm,sub_neg_eq_add,← two_smul ℝ,norm_smul]
    norm_num [two_mul]
  have hb : d (f (a i)) (f (b 1)) + d (f (a i)) (f (b (-1))) =
      d (f (b 1)) (f (b (-1))) := by
    rw [s.pair ok _ _ (right (by simp [arm])),s.pair ok _ _ (left (by simp [arm])),
      s.pair ok _ _ (sub (by simp [row,b,a])),opp]
  have equal : d (f (a i)) (f (c 1)) = d (f (a i)) (f (c (-1))) := by
    rw [s.pair ok _ _ (right (by simp [arm])),s.pair ok _ _ (left (by simp [arm]))]
    simp only [c,dist_self_add_right,norm_smul]
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  rw [← cp,← cm]
  exact ok.chord (hs.image f) s.free v₀ small fee bound cat mid hb equal
    (s.increment right (strip 1 (by simp))) (s.increment left (strip (-1) (by simp)))

end Vertical
end FiniteReflection
