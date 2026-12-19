module
public import RH.Prices.Planar.FiniteCross

@[expose] public section
/-! Bound both savings by completing squares. A violation would give
two internal weights, each bounded by four times the diameter. The
finite comparison already includes these weights to the required accuracy. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter ShortFit Unfixed
open scoped Classical
noncomputable section
namespace FiniteRoutes
variable {S : Type} {d : Distance S}

lemma route_bound (h : IsPseudo d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (x y z w p q : S) :
    t*d x y + u*d z w - (t*(d x p+d y q)+u*(d z p+d w q)) - d p q^2 ≤ (t^2+u^2)/2 := by
  have cut (a b : S) : d a b ≤ d a p + d b q + d p q := by
    linarith only [h.triangle a p b,h.triangle p q b,h.comm q b]
  linarith only [mul_le_mul_of_nonneg_left (cut x y) ht,
    mul_le_mul_of_nonneg_left (cut z w) hu,sq_nonneg (t-d p q),sq_nonneg (u-d p q)]

def Two (d : Distance S) (ε : ℝ) (t u : ℝ) (x y z w p q m n : S) : Prop :=
  2*(t*d x y + u*d z w) ≤
    t*(d x p+d y q)+u*(d z p+d w q)+
    (t*(d x m+d y n)+u*(d w m+d z n)) + d p q^2 + d m n^2 + (t^2+u^2)/2 + ε

lemma short (h : IsPseudo d) {t u H ε : ℝ} (hn : 0 ≤ H) (pos : 0 ≤ ε)
    (ht : t ∈ Set.Icc 0 (2*H)) (hu : u ∈ Set.Icc 0 (2*H))
    {x y z w p q m n : S} (c : Cross d H (ε/2) x y z w p q m n) :
    Two d ε t u x y z w p q m n := by
  let A := t*d x y + u*d z w - (t*(d x p+d y q)+u*(d z p+d w q)) - d p q^2
  let B := t*d x y + u*d z w - (t*(d x m+d y n)+u*(d w m+d z n)) - d m n^2
  let T := (t^2+u^2)/2
  have ha : A ≤ T := route_bound h ht.1 hu.1 x y z w p q
  have hb : B ≤ T := by
    have t1 := route_bound h ht.1 hu.1 x y w z m n
    rwa [h.comm w z] at t1
  suffices A+B ≤ T+ε by unfold Two; unfold A B T at this;linarith only [this]
  by_contra! bad
  let δ := (A+B-T)/2
  have hp : ε/2 < δ := by unfold δ;linarith only [bad]
  have ap : 0 < A-δ := by unfold δ;linarith
  have bp : 0 < B-δ := by unfold δ;linarith
  have va := Real.sq_sqrt ap.le
  have vb := Real.sq_sqrt bp.le
  have bound : T ≤ (2*H)^2 := by
    unfold T
    linarith only [pow_le_pow_left₀ ht.1 ht.2 2,pow_le_pow_left₀ hu.1 hu.2 2]
  have cap {v : ℝ} (e : v ≤ T) :
      2*Real.sqrt (v-δ) ∈ Set.Icc 0 (4*H) := by
    have le : Real.sqrt (v-δ) ≤ 2*H :=
      (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [e,bound,hp,pos]⟩)
    exact ⟨by positivity,by linarith only [le]⟩
  have step := c ht hu (cap ha) (cap hb) (by unfold δ T at va vb ⊢; linarith only [va,vb])
  unfold cost at step
  rw [← max_add_add_right] at step
  rcases le_max_iff.mp step with left|right
  · have z0 := sq_nonneg (d p q - Real.sqrt (A-δ))
    unfold A at va z0
    linarith only [hp,va,left,z0]
  · have z0 := sq_nonneg (d m n - Real.sqrt (B-δ))
    unfold B at vb z0
    linarith only [hp,vb,right,z0]

lemma clipped {t H a : ℝ} (b : a ≤ 2*H) :
    t*a - t^2/2 ≤ min t (2*H)*a - (min t (2*H))^2/2 := by
  rcases le_total t (2*H) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h),sq_nonneg (t-2*H)]

lemma unbounded (h : IsPseudo d) {t u H ε : ℝ} (hn : 0 ≤ H) (pos : 0 ≤ ε)
    (cap : ∀ i j, d i j ≤ H) (ht : 0 ≤ t) (hu : 0 ≤ u)
    {x y z w p q m n : S} (c : Cross d H (ε/2) x y z w p q m n) :
    Two d ε t u x y z w p q m n := by
  have small := short h hn pos
    ⟨le_min ht (by positivity : 0 ≤ 2*H),min_le_right _ _⟩
    ⟨le_min hu (by positivity : 0 ≤ 2*H),min_le_right _ _⟩ c
  have a := clipped (t:=t) (H:=H) (a:=2*d x y-(d x p+d y q+d x m+d y n))
    (by linarith only [cap x y,h.nonneg x p,h.nonneg y q,h.nonneg x m,h.nonneg y n])
  have b := clipped (t:=u) (H:=H) (a:=2*d z w-(d z p+d w q+d w m+d z n))
    (by linarith only [cap z w,h.nonneg z p,h.nonneg w q,h.nonneg w m,h.nonneg z n])
  unfold Two at *
  linarith only [small,a,b]

end FiniteRoutes
