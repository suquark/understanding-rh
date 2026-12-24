module
public import RH.Geometry.Integration.HeatUnit
public import RH.Geometry.Integration.HeatApprox
public import RH.Coefficients.Weights.FireSubset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! With positive integer weights p,q the two new step counts k+ql and k-pl
give the same displacement. Their weighted sum of squares is
(p+q)(k²+pq l²). For p=q=1 these are the usual two diagonal directions. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatUnit
open OAI.NumberTheory.Transcendence.Tensor BoseInsertion Filter

abbrev two (x y : Plane) (δ e : ℝ) (n : ℕ) : Idx n ⊕ Idx n → Pair :=
  Sum.elim (jumps x δ n) (jumps y e n)

theorem two_negative (x y : Plane) {δ e : ℝ} (hd : 0 < δ) (he : 0 < e) (n : ℕ)
    (i : Idx n ⊕ Idx n) : (two x y δ e n i).b < 0 := by
  rcases i with i|i
  · exact negative x hd n i
  · exact negative y he n i

variable {p q : ℕ} (hp : 0 < p) (hq : 0 < q)

private theorem fits {n : ℕ} {k l : ℤ} (ha : 0 < p)
    (hk : |k| ≤ (n:ℤ)) (hl : |l| ≤ (n:ℤ)) (q : ℕ) :
    |k+q*l| ≤ (((p+q)*n:ℕ):ℤ) := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ q by positivity),Nat.cast_mul,Nat.cast_add,add_mul]
  exact add_le_add (hk.trans (le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast ha))) (mul_le_mul_of_nonneg_left hl (by positivity))

include hp hq in
theorem turn (x y : Plane) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    SubsetCover
      (two ((p:ℝ) • x + (q:ℝ) • y) (((p:ℝ)*q) • (x-y))
        (((p:ℝ)+q)*d) (((p:ℝ)*q)*(((p:ℝ)+q)*d)) n)
      (two ((p:ℝ) • x) ((q:ℝ) • y) (p*d) (q*d) ((p+q)*n)) := by
  intro s
  obtain ⟨k,hk,px,bx⟩ := upper ((p:ℝ) • x + (q:ℝ) • y)
    (show 0 ≤ ((p:ℝ)+q)*d by positivity) s.toLeft
  obtain ⟨l,hl,py,by'⟩ := upper (((p:ℝ)*q) • (x-y))
    (show 0 ≤ ((p:ℝ)*q)*(((p:ℝ)+q)*d) by positivity) s.toRight
  have h₁ := fits hp hk hl q
  have h₂ : |k-p*l| ≤ (((p+q)*n:ℕ):ℤ) := by
    simpa only [mul_neg,← sub_eq_add_neg,add_comm q p] using
      fits hq hk (show |-l| ≤ (n:ℤ) by rwa [abs_neg]) p
  obtain ⟨r,pr,br⟩ := attain ((p:ℝ) • x) (p*d) h₁
  obtain ⟨t,pt,bt⟩ := attain ((q:ℝ) • y) (q*d) h₂
  refine ⟨r.disjSum t, ?_⟩
  rw [← Finset.toLeft_disjSum_toRight (u := s), two, two,
    Finset.sum_sumElim, Finset.sum_sumElim]
  constructor
  · rw [Pair.add_site, Pair.add_site, px, py, pr, pt]
    push_cast
    module
  · rw [Pair.add_b, Pair.add_b, br, bt]
    exact (add_le_add bx by').trans_eq (by push_cast; ring)

variable {Ω : Type*} {G : Filter Ω} {L : Ω → Plane → ℝ}
  (law : SubsetLaw G L) (even : ∀ z : Plane, ∀ᶠ u in G, L u (-z) = L u z)
  (scale : ∀ x : Plane, ∀ t : ℝ, 0 ≤ t → ∀ᶠ w in G, L w (t • x) = t * L w x)

include even scale in
private theorem scaled_price (x : Plane) {t : ℝ} (ht : 0 < t) (d : ℝ) (n : ℕ) :
    ∀ᶠ w in G, d * charge (L w) (t • x) (t*d) n = 2 * t * HeatGrid.sum (L w x) d n := by
  filter_upwards [price even (t • x) (t*d) n,scale x t ht.le] with w hw same
  rw [same,HeatGrid.sum_mul ht] at hw
  apply mul_left_cancel₀ ht.ne'
  linarith only [hw]

include hp hq law even scale in
theorem turn_sum (x y : Plane) {δ : ℝ} (hd : 0 < δ) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ u in G,
      HeatGrid.sum (L u ((p:ℝ) • x + (q:ℝ) • y)) δ n +
        (p:ℝ)*q * HeatGrid.sum (L u (x-y)) δ n ≤
      ((p:ℝ)+q) * (p * HeatGrid.sum (L u x) (δ/(p+q)) ((p+q)*n) +
        q * HeatGrid.sum (L u y) (δ/(p+q)) ((p+q)*n)) + ε := by
  have pp : 0 < (p:ℝ) := by positivity
  have qp : 0 < (q:ℝ) := by positivity
  let d := δ / ((p:ℝ)+q)
  have dp : 0 < d := by unfold d; positivity
  have e : ((p:ℝ)+q)*d = δ := mul_div_cancel₀ _ (by positivity)
  have cover := turn hp hq x y dp n
  rw [e] at cover
  have read := law _ _ (two_negative _ _ hd (mul_pos (mul_pos pp qp) hd) n)
    (two_negative _ _ (mul_pos pp dp) (mul_pos qp dp) ((p+q)*n)) cover
    (2*ε/δ) (by positivity)
  filter_upwards [read,price even ((p:ℝ) • x + (q:ℝ) • y) δ n,
      scaled_price even scale (x-y) (mul_pos pp qp) δ n,
      scaled_price even scale x pp d ((p+q)*n),
      scaled_price even scale y qp d ((p+q)*n)] with u hu hg hw hx hy
  conv at hu => lhs; rw [Fintype.sum_sum_type]
  conv at hu => rhs; lhs; rw [Fintype.sum_sum_type]
  change charge (L u) _ δ n + charge (L u) _ (((p:ℝ)*q)*δ) n ≤
    charge (L u) _ (p*d) ((p+q)*n) + charge (L u) _ (q*d) ((p+q)*n) + 2*ε/δ at hu
  have a := mul_le_mul_of_nonneg_left hu hd.le
  rw [mul_add δ _ (2*ε/δ), ← mul_div_assoc δ (2*ε) δ, mul_div_cancel_left₀ _ hd.ne'] at a
  have b := congrArg (((p:ℝ)+q) * ·) (congrArg₂ (·+·) hx hy)
  rw [←mul_add,←mul_assoc,e] at b
  change _ ≤ ((p:ℝ)+q) * (p * HeatGrid.sum (L u x) d ((p+q)*n) +
    q * HeatGrid.sum (L u y) d ((p+q)*n)) + ε
  linarith only [a,hg,hw,b]
end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatUnit
end
