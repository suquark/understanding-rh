module
public import RH.Geometry.Approximation.SphereStrip

/-! Discard thresholds inside a short interval. Each remaining term
is affine near the origin. Subtract that affine function from the sum. -/
@[expose] public noncomputable section
open Real
namespace SphereGrid

def gate (a b x : ℝ) :=
  if |b| < a then 0 else ((if 0 ≤ b then x else -x) - |b|)⁺

def chord (q x y z : ℝ) := x-z-q*(y-z)

lemma change {q x y a c : ℝ} (eq : q*y = x) (hy : |y| ≤ a) (hc : a ≤ |c|) :
    chord q (x-c)⁺ (y-c)⁺ (-c)⁺ = gate a c x := by
  rw [gate,ite_eq_right hc.not_gt,chord]
  have b := abs_le.mp (hy.trans hc)
  split
  · rename_i p
    rw [abs_of_nonneg p] at b ⊢
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr b.2),posPart_eq_zero.mpr (neg_nonpos.mpr p)]
    ring
  · rename_i p
    rw [abs_of_neg (lt_of_not_ge p)] at b ⊢
    rw [posPart_of_nonneg (show 0 ≤ y-c by linarith),posPart_of_nonneg (show 0 ≤ -c by linarith),
      show y - c - -c = y by ring,eq]
    simp only [posPart_def]
    grind

private lemma move {x y d : ℝ} (h : |x-y| ≤ d) : |x⁺-y⁺| ≤ d := by
  simp only [abs_le,posPart_def] at *
  grind

lemma gate_close {x v y r a q b c w : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ a) (qq : 0 ≤ q) (qa : q*a = r) (eq : q*y = x)
    (hb : |b-c| ≤ a*a) (hb' : |b-c| ≤ a) (dv : |x-v| ≤ w)
    {E : ℝ} (e : 0 ≤ E ∧ (|b| ≤ 2*a → 1 ≤ E)) :
    |chord q (x-b)⁺ (y-b)⁺ (-b)⁺ - gate a c v| ≤ w + 4*a*r + 2*r*E := by
  have rp := ha.le.trans hr
  have nn := (abs_nonneg _).trans dv
  rcases lt_or_ge |c| a with near|far
  · have small : |b| ≤ 2*a :=
      by linarith only [abs_sub_abs_le_abs_sub b c,hb',near]
    have X := abs_le.mp (move (x:=x-b) (y:=-b) (d:=r) (by simpa using hx))
    have Y := abs_le.mp (move (x:=y-b) (y:=-b) (d:=a) (by simpa using hy))
    rw [gate,ite_eq_left near,sub_zero,chord,abs_le]
    constructor <;> linarith only [X,mul_le_mul_of_nonneg_left Y.1 qq,
      mul_le_mul_of_nonneg_left Y.2 qq,qa,nn,mul_nonneg ha.le rp,
      mul_le_mul_of_nonneg_left (e.2 small) rp]
  have D : |gate a c x - gate a c v| ≤ w := by
    rw [gate,gate,ite_eq_right far.not_gt,ite_eq_right far.not_gt]
    apply move
    split <;> simp only [abs_le] at dv ⊢ <;> constructor <;> linarith only [dv]
  have B (z : ℝ) : |(z-b)⁺-(z-c)⁺| ≤ a*a :=
    move (by simpa [abs_sub_comm c b] using hb)
  have X := abs_le.mp (B x)
  have Y := abs_le.mp (B y)
  have Z : |(-b)⁺ - (-c)⁺| ≤ a*a := by simpa using B 0
  have cost : q*(a*a) = a*r := by rw [←mul_assoc,qa,mul_comm]
  refine (abs_sub_le _ (gate a c x) _).trans ?_
  rw [← change eq hy far,chord,chord]
  rw [← change eq hy far,chord] at D
  have l := abs_le.mp Z
  suffices |(x-b)⁺-(-b)⁺-q*((y-b)⁺-(-b)⁺)-
      ((x-c)⁺-(-c)⁺-q*((y-c)⁺-(-c)⁺))| ≤ 4*a*r by
    linarith only [this,D,mul_nonneg rp e.1]
  rw [abs_le]
  constructor <;> linarith only [X,l,cost,mul_le_mul_of_nonneg_left hr ha.le,
    mul_le_mul_of_nonneg_left Y.1 qq,mul_le_mul_of_nonneg_left Y.2 qq,
    mul_le_mul_of_nonneg_left l.1 qq,mul_le_mul_of_nonneg_left l.2 qq]

end SphereGrid
end
