module
public import RH.Prices.Fractions.SpreadRows
public import RH.Geometry.Grid.Triangle

/-! Distances on a finite list of prescribed positions.
The two coordinates of a position always refer to the marked triangle.
Only the proportions of parallel segments are used here. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

namespace Uniform
def pair (x : Plane) : V := (x 0,x 1)
def pt (x : V) : Plane := GridApprox.xy x.1 x.2
@[simp] lemma pair_pt (x : V) : pair (pt x) = x := rfl
@[simp] lemma pt_pair (x : Plane) : pt (pair x) = x := by
  ext j
  fin_cases j <;> rfl
@[simp] lemma pair_sub (x y : Plane) : pair (x-y) = pair x-pair y := rfl
@[simp] lemma pair_smul (t : ℝ) (x : Plane) : pair (t • x) = t • pair x := rfl
@[simp] lemma pair_zero : pair 0 = 0 := rfl
@[simp] lemma pt_zero : pt 0 = 0 := by simpa using pt_pair 0

def shrink (m : ℕ) (x : Plane) : V := (1/4,1/4) + (1/(m:ℝ)) • pair x

lemma shrink_mem (x : Plane) : ∀ᶠ m : ℕ in atTop, shrink m x ∈ U := by
  obtain ⟨k,h⟩ := exists_nat_gt (4*(|x 0| + |x 1|))
  filter_upwards [eventually_ge_atTop k] with m hm
  have b : 4*(|x 0| + |x 1|) < (m:ℝ) := h.trans_le (by exact_mod_cast hm)
  have pos : (0:ℝ) < m := lt_of_le_of_lt (by positivity) b
  have low (y : ℝ) (hy : 4*|y| < (m:ℝ)) : 0 ≤ 1/4 + 1/(m:ℝ)*y := by
    rw [one_div (m:ℝ),inv_mul_eq_div,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ pos]
    linarith only [neg_le_abs y,hy]
  have high : (x 0+x 1)/(m:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ pos]
    linarith only [b,le_abs_self (x 0),le_abs_self (x 1),pos]
  change 0 ≤ 1/4 + 1/(m:ℝ)*x 0 ∧ 0 ≤ 1/4 + 1/(m:ℝ)*x 1 ∧
    1/4 + 1/(m:ℝ)*x 0 + (1/4 + 1/(m:ℝ)*x 1) ≤ 1
  refine ⟨low _ (by linarith only [b,abs_nonneg (x 1)]),low _ (by linarith only [b,abs_nonneg (x 0)]),?_⟩
  rw [one_div (m:ℝ),inv_mul_eq_div,inv_mul_eq_div]
  rw [add_div] at high
  linarith only [high]

lemma shrink_sub (m : ℕ) (a b : Plane) :
    shrink m b - shrink m a = (1/(m:ℝ)) • pair (b-a) := by
  simp only [shrink,pair_sub,add_sub_add_left_eq_sub,smul_sub]

abbrev Row (K : Type) [Field K] := Obj K Plane → ℝ
def length (w : Row K) (x : Plane) := distTable w 0 x
def metric (w : Row K) : Distance V := Distance.pull (distTable w) pt
def size (v : Plane) := |v 0| + |v 1|

/-- Every listed displacement relation may be required on the same row.
The rows for two different lists need not agree. -/
structure Regular (G : Filter (Row K)) : Prop where
  batch : ∀ {P : Row K → Prop}, (∀ B : Rows K Plane, ∀ᶠ w in B.rows, P w) → ∀ᶠ w in G, P w
  pseudo : ∀ᶠ w in G, IsPseudo (distTable w)
  parallel : ∀ (a b c d : Plane) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    b-a = t • (d-c) → ∀ᶠ w in G, distTable w a b = t * distTable w c d
  cap : ∀ a b : V, a ∈ U → b ∈ U → ∀ᶠ w in G, metric w a b ≤ 1

namespace Regular
variable {G : Filter (Row K)} (h : Regular G)
include h

theorem laws : Sheet G id :=
  ⟨h.batch fun B => B.laws.zero,fun x => h.batch fun B => B.laws.nonneg x,
    fun u v => h.batch fun B => B.laws.mul u v,fun u c => h.batch fun B => B.laws.tx u c⟩

theorem length_nonneg (x : Plane) : ∀ᶠ w in G, 0 ≤ length w x :=
  h.pseudo.mono fun _ m => Rows.dNonneg m _ _

theorem shift (x y : Plane) : ∀ᶠ w in G, distTable w x y = length w (x-y) := by
  filter_upwards [h.parallel y x 0 (x-y) 1 ⟨zero_le_one,le_rfl⟩ (by simp),h.pseudo] with w e d
  rw [d.comm, e, one_mul]; rfl

theorem length_small (x : Plane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ w in G, length w (t • x) = t*length w x :=
  h.parallel 0 (t • x) 0 x t ht (by simp)

theorem length_positive_scale (x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ w in G, length w (t • x) = t*length w x := by
  rcases le_total t 1 with u | u
  · exact h.length_small x ⟨ht,u⟩
  have hp := zero_lt_one.trans_le u
  filter_upwards [h.length_small (t • x) (t:=t⁻¹)
    ⟨inv_nonneg.mpr ht,inv_le_one_of_one_le₀ u⟩] with w e
  rw [inv_smul_smul₀ hp.ne'] at e
  rw [e,mul_inv_cancel_left₀ hp.ne']

theorem length_neg (x : Plane) : ∀ᶠ w in G, length w (-x) = length w x := by
  filter_upwards [h.shift 0 x] with w e
  simpa only [zero_sub,length] using e.symm

theorem length_scale (x : Plane) (t : ℝ) :
    ∀ᶠ w in G, length w (t • x) = |t| * length w x := by
  rcases le_total 0 t with pos|neg
  · rw [abs_of_nonneg pos]
    exact h.length_positive_scale x pos
  · rw [abs_of_nonpos neg]
    filter_upwards [h.length_positive_scale x (neg_nonneg.mpr neg),h.length_neg (t • x)] with w a b
    rwa [neg_smul,b] at a

theorem length_add (x y : Plane) :
    ∀ᶠ w in G, length w (x+y) ≤ length w x + length w y := by
  filter_upwards [h.shift (x+y) x,h.pseudo] with w e d
  rw [add_sub_cancel_left] at e
  have h' := d.triangle 0 x (x+y)
  rw [d.comm x,e] at h'
  exact h'

theorem length_upper (x : Plane) : ∀ᶠ w in G, length w x ≤ size x := by
  let a := pt (1,0)
  let b := pt (0,1)
  have decomp : x = (x 0) • a + (x 1) • b := by
    ext j
    fin_cases j <;> simp [a,b,pt,GridApprox.xy]
  have top (v : V) (hv : v ∈ U) : ∀ᶠ w in G, length w (pt v) ≤ 1 := by
    simpa only [metric,Distance.pull,show ((0,0) : V) = 0 from rfl,pt_zero,length]
      using h.cap (0,0) v (by norm_num [U]) hv
  filter_upwards [h.length_add (x 0 • a) (x 1 • b),h.length_scale a (x 0),h.length_scale b (x 1),
    top (1,0) (by norm_num [U]),top (0,1) (by norm_num [U])] with w f r s i j
  rw [← decomp,r,s] at f
  exact f.trans (add_le_add (mul_le_of_le_one_right (abs_nonneg _) i)
    (mul_le_of_le_one_right (abs_nonneg _) j))

end Regular
end Uniform
end InsertRows
end
