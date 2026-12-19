module
public import RH.Geometry.Integration.Primitive
@[expose] public noncomputable section
open Set Filter Real Topology
open scoped Classical
namespace ArcCost

def root (s x : ℝ) := √(s^2 - x^2)
def arc (y r : ℝ) := if y < r then root r y - y * arccos (y/r) else 0
def jump (y r : ℝ) : ℝ := if y < r then 1 else 0

variable {s x k y : ℝ}

lemma root_pos (hx : 0 ≤ x) (hs : x < s) : 0 < root s x :=
  sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
lemma root_sq (hx : 0 ≤ x) (hs : x ≤ s) : root s x ^ 2 = s^2 - x^2 :=
  sq_sqrt (sub_nonneg.mpr (by nlinarith))
lemma root_lt (hy : 0 ≤ y) (hx : 0 ≤ x) (_hs : y < s) :
    y < root s x ↔ x < root s y := by
  unfold root
  rw [lt_sqrt hy,lt_sqrt hx]
  constructor <;> intro h <;> linarith only [h]
lemma root_der (hx : 0 ≤ x) (hs : x < s) :
    HasDerivAt (root s) (-x/root s x) x := by
  have k := root_pos hx hs
  convert! (((hasDerivAt_id' x).fun_pow 2).const_sub (s^2)).sqrt
    (by dsimp; nlinarith : s^2 - x^2 ≠ 0) using 1
  simp only [root,Nat.cast_ofNat, Nat.reduceSub,pow_one,mul_one]
  ring

/-- A square-root identity supplies both the domain and the factor in
the derivative of the inverse trigonometric functions. -/
lemma sin_der {f : ℝ → ℝ} {f' a : ℝ} (h : HasDerivAt f f' x)
    (ha : 0 < a) (h2 : a^2 = 1 - f x ^ 2) :
    HasDerivAt (fun t => arcsin (f t)) ((1/a)*f') x := by
  have q : -1 < f x ∧ f x < 1 := by constructor <;> nlinarith
  have d := (hasDerivAt_arcsin q.1.ne' q.2.ne).comp x h
  rwa [← h2,sqrt_sq ha.le] at d

lemma cos_der {f : ℝ → ℝ} {f' a : ℝ} (h : HasDerivAt f f' x)
    (ha : 0 < a) (h2 : a^2 = 1 - f x ^ 2) :
    HasDerivAt (fun t => arccos (f t)) (-(1/a)*f') x := by
  have q : -1 < f x ∧ f x < 1 := by constructor <;> nlinarith
  have d := (hasDerivAt_arccos q.1.ne' q.2.ne).comp x h
  rwa [← h2,sqrt_sq ha.le] at d

/-- Evaluation along the circle of radius sqrt(s²-x²). -/
def primitive (s y k x : ℝ) :=
  x * root k x / 2 - y * x * arccos (y / root s x) +
  (s^2+y^2) / 2 * arcsin (x/k) - s*y * arcsin (y*x/(k*root s x))

set_option maxHeartbeats 700000 in
lemma derivative (hy : 0 < y) (hs : y < s) (e : k = root s y)
    (hx : 0 < x) (l : x < k) :
    HasDerivAt (primitive s y k) (arc y (root s x)) x := by
  have sp := hy.trans hs
  have kp : 0 < k := hx.trans l
  have ke : k^2 = s^2 - y^2 := e ▸ root_sq hy.le hs.le
  have ks : k < s := by nlinarith
  have lt := l.trans ks
  have rp := root_pos hx.le lt
  have wp := root_pos hx.le l
  have re := root_sq hx.le lt.le
  have we := root_sq hx.le l.le
  have yr : y < root s x := (root_lt hy.le hx.le hs).mpr (e ▸ l)
  have w : root (root s x) y = root k x := by
    unfold root at *
    congr 1
    rw [re,ke]
    ring
  have d1 : HasDerivAt (fun t => arccos (y / root s t))
      (-(1/(root k x / root s x))*((0*root s x-y*(-x/root s x))/root s x^2)) x := by
    apply cos_der ((hasDerivAt_const x y).div (root_der hx.le lt) rp.ne') (by positivity)
    dsimp
    rw [div_pow,div_pow]
    field_simp
    rw [we,re,ke]
    ring
  have d2 : HasDerivAt (fun t => arcsin (t/k)) ((1/(root k x/k))*(1/k)) x := by
    apply sin_der ((hasDerivAt_id' x).div_const k) (by positivity)
    rw [div_pow,div_pow,we]
    field_simp
  have d3 : HasDerivAt (fun t => arcsin (y*t/(k*root s t)))
      ((1/(s*root k x/(k*root s x)))*((y*1*(k*root s x)-y*x*(k*(-x/root s x)))/(k*root s x)^2)) x := by
    apply sin_der (((hasDerivAt_id' x).const_mul y).div ((root_der hx.le lt).const_mul k)
      (mul_pos kp rp).ne') (by positivity)
    dsimp
    rw [div_pow,div_pow]
    field_simp
    rw [we,re,ke]
    ring
  rw [arc,ite_eq_left yr,w]
  convert! (((((hasDerivAt_id' x).mul (root_der hx.le l)).div_const 2).sub
    (((hasDerivAt_id' x).const_mul y).mul d1)).add
      (d2.const_mul ((s^2+y^2)/2))).sub (d3.const_mul (s*y)) using 1
  field_simp
  rw [we,re,ke]
  ring_nf
  rw [we,ke]
  ring

theorem arc_total (hy : 0 < y) (hs : 0 < s) :
    Total 0 s (fun u => arc y (root s u)) (π / 4 * (s-y)⁺^2) := by
  rcases lt_or_ge y s with lt | le
  · let k := root s y
    have kp := root_pos hy.le lt
    have ke : k^2 = s^2 - y^2 := root_sq hy.le lt.le
    have ks : k < s := by nlinarith
    have val : root s k = y := by
      unfold root
      rw [ke,sub_sub_cancel,sqrt_sq hy.le]
    have e : primitive s y k k - primitive s y k 0 = π / 4 * (s-y)⁺^2 := by
      have wk : root k k = 0 := by simp [root]
      have pk : 0 < k := kp
      rw [primitive,primitive,wk,val,div_self hy.ne',div_self pk.ne',mul_comm y k,
        div_self (mul_pos pk hy).ne',arcsin_one,arccos_one,posPart_eq_self.mpr (by linarith)]
      simp only [zero_mul,mul_zero,zero_div,arcsin_zero]
      ring
    rw [← e]
    apply Total.capped kp ks.le
    · have rn (u : ℝ) (hu : u ∈ Icc 0 k) : root s u ≠ 0 :=
        (root_pos hu.1 (hu.2.trans_lt ks)).ne'
      have pk : 0 < k := kp
      have nr (u : ℝ) (hu : u ∈ Icc 0 k) : k * root s u ≠ 0 :=
        mul_ne_zero pk.ne' (rn u hu)
      have cr (a : ℝ) : ContinuousOn (root a) (Icc 0 k) := by unfold root; fun_prop
      unfold primitive
      fun_prop (disch := first | exact pk.ne' | apply rn _ (by assumption) | apply nr _ (by assumption))
    · exact fun x i => derivative hy lt rfl i.1 i.2
    · intro x h _
      have n : ¬y < root s x := fun g => h.not_ge ((root_lt hy.le (kp.trans h).le lt).mp g).le
      exact ite_eq_right n
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr le)]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    apply (Total.zero _ _).congr
    intro x hx
    have sq := root_sq hx.1.le hx.2.le
    have n : ¬y < root s x := by nlinarith [sq_nonneg x]
    exact (ite_eq_right n).symm

theorem jump_total (hy : 0 < y) (hs : 0 < s) :
    Total 0 s (fun u => jump y (root s u)) (root s y) := by
  rcases lt_or_ge y s with lt | le
  · have kp := root_pos hy.le lt
    have ks : root s y ≤ s := by nlinarith [root_sq hy.le lt.le]
    have h : root s y = (fun x : ℝ => x) (root s y) - (fun x : ℝ => x) 0 := (sub_zero _).symm
    rw [h]
    refine Total.capped kp ks _ continuousOn_id ?_ ?_
    · intro x i
      rw [jump,ite_eq_left ((root_lt hy.le i.1.le lt).mpr i.2)]
      exact hasDerivAt_id' x
    · intro x g _
      exact ite_eq_right (fun k => g.not_ge ((root_lt hy.le (kp.trans g).le lt).mp k).le)
  · rw [root,sqrt_eq_zero_of_nonpos (by nlinarith)]
    apply (Total.zero _ _).congr
    intro x hx
    have n : ¬y < root s x := by nlinarith [root_sq hx.1.le hx.2.le,sq_nonneg x]
    exact (ite_eq_right n).symm
end ArcCost
