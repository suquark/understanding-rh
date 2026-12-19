module
public import RH.Prices.Fractions.ForceRows
public import RH.Prices.Planar.Routes

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable {A : Rows K I} {d : Distance I}

/-- Put the requested additive error on the second pair.
The argument does not divide by the common step length H. -/
lemma turn {H ε : ℝ} (hh : 0 ≤ H) (he : 0 < ε)
    (r : FiniteRoutes.Routes d (ε^2/2)) (x y p q a b : I)
    (l : d x p + d y a ≤ d x y-H) (w : d x q + d y b ≤ d x y-H)
    (pa : d p a ≤ H) (qb : d q b ≤ H) :
    2*d p q ≤ d a q + d p b + ε := by
  have z := r.two_routes (show 0 ≤ 2*H by positivity) he.le x y p q p a q b
  rw [r.self,r.self,r.comm q a] at z
  apply le_of_mul_le_mul_left _ he
  linarith only [z,mul_le_mul_of_nonneg_left l hh,mul_le_mul_of_nonneg_left w hh,
    pow_le_pow_left₀ (Rows.dNonneg r.toIsPseudo p a) pa 2,
    pow_le_pow_left₀ (Rows.dNonneg r.toIsPseudo q b) qb 2]

/-- The square root is a fixed coefficient of a linear test. -/
def stride (i j : ℝ) := Real.sqrt ((i-j)^2+i+j)

lemma stride_sq {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    (stride i j)^2 = (i-j)^2+i+j := Real.sq_sqrt (by positivity)

lemma turn_row [Fintype I] (s : Sharp A) {i j h : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hh : 0 ≤ h) (x y p q a b : I)
    (row : A.sees (fun d =>
      d x p + d y a ≤ d x y-h*d x y ∧ d x q + d y b ≤ d x y-h*d x y ∧
      d p a ≤ h*d x y ∧ d q b ≤ h*d x y ∧
      d a q ≤ stride i (j+1)*(h*d x y) ∧ d p b ≤ stride (i+1) j*(h*d x y))) :
    A.sees (fun d => d p q ≤ stride (i+1) (j+1)*(h*d x y)) := by
  have step : A.sees (fun d => 2*d p q ≤ d a q + d p b) := by
    apply s.le (fun d => 2*d p q) (fun d => d a q + d p b)
    intro ε he
    filter_upwards [row,FiniteRoutes.routes A.laws A.cap (show 0 < ε^2/2 by positivity)]
      with v r test
    exact turn (mul_nonneg hh (Rows.dNonneg test.toIsPseudo x y)) he test x y p q a b
      r.1 r.2.1 r.2.2.1 r.2.2.2.1
  have a₁ : 0 ≤ i+1 := by positivity
  have b₁ : 0 ≤ j+1 := by positivity
  have avg : stride i (j+1) + stride (i+1) j ≤ 2 * stride (i+1) (j+1) := by
    apply le_of_sq_le_sq _ (by unfold stride; positivity)
    linarith only [sq_nonneg (stride i (j+1)-stride (i+1) j), stride_sq hi b₁,
      stride_sq a₁ hj, stride_sq a₁ b₁]
  filter_upwards [step,row,A.meaning] with v bound r test
  linarith only [bound,r.2.2.2.2.1,r.2.2.2.2.2,
    mul_le_mul_of_nonneg_right avg (mul_nonneg hh (Rows.dNonneg test x y))]

def position (d : Distance I) (x y p : I) (i h : ℝ) :=
  d x p + i*(h*d x y) ≤ d x y ∧ d p y ≤ i*(h*d x y)

lemma position_keep {B : Rows K J} {f : I → J} (k : Keeps A f B)
    {x y p : I} {i h : ℝ} (ok : A.sees fun d => position d x y p i h) :
    B.sees (fun d => position d (f x) (f y) (f p) i h) :=
  (k.le (fun d => d x p + i*(h*d x y)) (fun d => d x y)
    (ok.mono fun _ u => u.1)).and
  (k.le (fun d => d p y) (fun d => i*(h*d x y))
    (ok.mono fun _ u => u.2))

lemma next {i : ℕ} {h : ℝ} {x y p a : I} (m : IsPseudo d)
    (prior : position d x y p ((i:ℝ)+1) h)
    (move : Between d p y a (1/((i:ℝ)+1))) :
    d p a ≤ h*d x y ∧ d x p + d y a ≤ d x y-h*d x y ∧ position d x y a i h := by
  have f : (1:ℝ)/((i:ℝ)+1) ∈ Set.Icc 0 1 := ⟨by positivity, by
    rw [div_le_iff₀ (by positivity)]
    simp⟩
  have u := move.1.trans_le (mul_le_mul_of_nonneg_left prior.2 f.1)
  have v := move.2.trans_le (mul_le_mul_of_nonneg_left prior.2 (sub_nonneg.mpr f.2))
  rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul] at u
  rw [sub_mul,← mul_assoc ((1:ℝ)/_),one_div,inv_mul_cancel₀ (by positivity),one_mul] at v
  exact ⟨u,by linarith only [m.comm y a,v,prior.1],
    by linarith only [prior.1,u,m.triangle x p a],by linarith only [v]⟩

end InsertRows
