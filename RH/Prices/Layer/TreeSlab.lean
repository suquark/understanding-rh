module
public import RH.Geometry.Grid.Displacement

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset Tensor Tensor.WireGeometry
open scoped Classical BigOperators RealInnerProductSpace unitInterval
variable {ι : Type} [Fintype ι]

section Tree
variable {X : Type} [PseudoMetricSpace X]
variable (C : Mesh ι X → Mesh ι X → Mesh ι X → Prop)

/-- The two alignments of one layer and the price comparison on its translations. -/
structure Layer (u v w : Mesh ι X) : Prop where
  direct : ∀ x y, dist (w x) (w y) ≤ dist (u x) (u y)/2 + dist (v x) (v y)/2
  reversed : ∀ x y, dist (w x) (w y) ≤ dist (v x) (u y)/2 + dist (u x) (v y)/2
  fixed : ∀ x z, dist (w x) z ≤ dist (u x) z/2 + dist (v x) z/2
  price : ∀ s, C (fun x => u (x+s)) (fun x => v (x+s)) (fun x => w (x+s))

def History (f : Mesh ι X) : List (ι → ℕ) → Mesh ι X → Prop
  | [], g => g = f
  | s :: ss, g => ∃ u, History f ss u ∧ Layer C u (fun x => u (x+s)) g

def Averaged (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x+y))) →
    (∀ u v w, P u → P v →
      (∀ x z, dist (w x) z ≤ dist (u x) z/2 + dist (v x) z/2) → C u v w → P w) →
    P g
end Tree

/-- A chord is tested only at the prescribed point of the inserted layer. -/
structure SlabTests {X : Type} (d : Distance X) (τ : ℝ)
    (g : Mesh ι X) (F : ι → X) (y : (ι → ℕ) → ι → X) : Prop where
  chord : ∀ x i j, d (y x i) (y x j) ≤ τ * d (F i) (F j)
  cn : ∀ x i z,
    d z (y x i) ^ 2 ≤ (1 - τ) * d z (g x) ^ 2 + τ * d z (F i) ^ 2 -
      (1 - τ) * τ * d (g x) (F i) ^ 2 + τ^3

structure SlabSamples {X : Type} [PseudoMetricSpace X] (f : Mesh ι X) (a : ι → X)
    (ss : List (ι → ℕ)) (τ : I)
    (C : Mesh ι X → Mesh ι X → Mesh ι X → Prop) where
  g : Mesh ι X
  y : (ι → ℕ) → ι → X
  rows : History C f ss g
  law : SlabTests (dist : Distance X) τ g a y

structure Slab (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [PseudoMetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  probe : Direction ι → X
  spare : 2*r.h ≤ t
  room : 2 * r.h * extent v ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ k,
    |dist (g x) (probe k) - dist (pos v (N r b) x) ((r.n:ℝ) • vector v k)| ≤ t
  span : ∀ i j,
    r.h * dist (probe (.inl i)) (probe (.inl j)) ≤ dist (v i) (v j) + r.h
  y : (ι → ℕ) → ι → X
  law : SlabTests (dist : Distance X) (Frame.time r b) g (fun i => probe (.inl i)) y

namespace Slab
open _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.Frame
variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [PseudoMetricSpace X]
variable (D : Slab v r b t X) {x : ι → ℕ} (i j : ι)

def F (i : ι) := D.probe (.inl i)

include D in
lemma tol : r.h ≤ t := by linarith only [D.spare,r.hpos]

include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol

lemma m_pos : 0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega

def pot (k : Direction ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.probe k) ^ 2

def trend (r b : Batch) (v : ι → Vec) (k : Direction ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • vector v k‖^2 - 2*⟪pos v (N r b) x, vector v k⟫

def err (v : ι → Vec) (u t : ℝ) : ℝ := t * (2*(u+t) + (extent v)^2)

lemma reach_and_pot (k : Direction ι) (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.probe k) ≤ ‖vector v k‖ + t ∧
    |D.pot k x - trend r b v k x| ≤ err v ‖vector v k‖ t := by
  let w := vector v k
  let u := pos v (N r b) x
  let a := dist u ((r.n:ℝ) • w)
  let d := dist (D.g x) (D.probe k)
  have ha : 0 ≤ a := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx k
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun j => (mem_box.mp hx j).trans D.m_le)
  have hr2 : 2*r.h ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast r.two_le : (2:ℝ) ≤ r.n) hr.le).trans r.n_mul_h.le
  have ref : r.h*a ≤ ‖w‖ + t/2 := by
    have h : a ≤ ‖u‖ + r.n * ‖w‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n:ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    linear_combination r.h*h + r.h*hu + D.room/2 + ‖w‖*r.n_mul_h
  have farD : r.h*d ≤ ‖w‖+t := by
    linear_combination r.h*(abs_le.mp diff).2 + ref + t*hr2/2
  refine ⟨farD, ?_⟩
  unfold err
  rw [mul_add]
  refine (abs_sub_le _ (r.h * a^2) _).trans (add_le_add ?_ ?_)
  · change |r.h * d^2 - _| ≤ _
    rw [show r.h * d^2 - r.h * a^2 = (d-a)*(r.h*d+r.h*a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r.h*d+r.h*a by positivity)]
    refine mul_le_mul diff ?_ (by positivity) ht.le
    change r.h*d+r.h*a ≤ 2*(‖w‖+t)
    linarith only [farD,ref,ht]
  · have e : r.h * a^2 - trend r b v k x = r.h * ‖u‖^2 := by
      change r.h * dist u ((r.n:ℝ) • w)^2 -
        (r.h*‖(r.n:ℝ) • w‖^2 - 2*⟪u,w⟫) = _
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      linear_combination -2 * ⟪u, w⟫ * r.n_mul_h
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le

/-- Discrete derivative of one potential along a coordinate line. -/
def progress (i : ι) (k : Direction ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot k x - D.pot k (x + step i 1))

lemma mean_progress (k : Direction ι) :
    |(𝔼 x ∈ grid ι D.m, D.progress i k x) - 2*⟪v i, vector v k⟫| ≤
      4*err v ‖vector v k‖ t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) (2*_), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot k x - trend r b v k x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left, Nat.cast_one]
  have hN : (N r b : ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i, vector v k⟫ * (mul_inv_cancel₀ hN)

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

lemma loss_nonneg (x : ι → ℕ) (i : ι) : 0 ≤ D.loss x i := by unfold loss; positivity

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

lemma pair_nonneg (x : ι → ℕ) (i j : ι) : 0 ≤ D.pair x i j := by unfold pair; positivity

lemma pair_le (x : ι → ℕ) (i j : ι) :
    D.pair x i j ≤ dist (v i) (v j) + r.h := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact D.law.chord x i j

/-- One original direction controls the displacement of its chord endpoint. -/
lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i (.inl i) x ≤ 2*(‖v i‖ + t)^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot (.inl i) (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have lo := sub_nonneg.mpr (time r b).property.2
  have pay := pow_le_pow_left₀ r.hpos.le
    (D.tol.trans (le_add_of_nonneg_left (norm_nonneg (v i)))) 2
  rw [← n_mul_time r b] at pay
  unfold loss progress pot
  rw [← n_mul_time r b]
  simp only [vector] at hb
  linear_combination (N r b : ℝ)^2 *
    D.law.cn x i (D.g (x+step i 1)) +
      (1-((time r b):ℝ))*ha + hb + ((time r b):ℝ)*pay

lemma loss_avg : (𝔼 x ∈ grid ι D.m, D.loss x i) ≤ lossBound v t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i (.inl i))).1
  simp only [vector,real_inner_self_eq_norm_sq,err] at hp
  have ht := D.tol_pos
  linear_combination hl + hp + 12*t*norm_le_extent v i + 8*t*extent_nonneg v

/-- Both finite differences use the *same* remote site in direction v i - v j.
The squared distance at the starting point cancels before we take the mean. -/
lemma gap_step (hx : x ∈ grid ι D.m) :
    D.progress i (.inr (i,j)) x - D.progress j (.inr (i,j)) x ≤
    2*(dist (v i) (v j)+t) * (D.loss x i + D.pair x i j + D.loss x j) := by
  let a := D.g (x + step i 1)
  let c := D.g (x + step j 1)
  let k : Direction ι := .inr (i,j)
  let u := D.probe k
  have tri : N r b * dist a c ≤ D.loss x i + D.pair x i j + D.loss x j := by
    unfold loss pair
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((dist_triangle_right a c (D.y x j)).trans
        (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
  have len : r.h * (dist c u + dist a u) ≤ 2*(dist (v i) (v j)+t) := by
    rw [mul_add, two_mul, dist_eq_norm (v i)]
    exact add_le_add (D.reach_and_pot k (grid_unit_step hx j)).1
      (D.reach_and_pot k (grid_unit_step hx i)).1
  have sub : (N r b:ℝ)*(dist c u-dist a u) ≤ D.loss x i + D.pair x i j + D.loss x j :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_dist_sub_le c a u).trans_eq
      (dist_comm c a))) (Nat.cast_nonneg _)).trans tri
  have hp := r.hpos
  have ub := mul_le_mul_of_nonneg_left sub
    (show 0 ≤ r.h * (dist c u + dist a u) by positivity)
  have h := ub.trans (mul_le_mul_of_nonneg_right len ((by positivity :
    (0:ℝ) ≤ N r b * dist a c).trans tri))
  refine le_trans (le_of_eq ?_) h
  unfold progress pot
  dsimp only [a,c,u,k]
  ring

lemma pair_avg :
    (𝔼 x ∈ grid ι D.m, |D.pair x i j - dist (v i) (v j)|) ≤ pairBound v t := by
  let d := dist (v i) (v j)
  let a := 𝔼 x ∈ grid ι D.m, D.pair x i j
  let z := d+t-a-2*lossBound v t
  have ne := grid_nonempty (ι:=ι) D.m_pos
  have ht := D.tol_pos
  have hd : 0 ≤ d := dist_nonneg
  have hi := (abs_le.mp (D.mean_progress i (.inr (i,j)))).1
  have hj := (abs_le.mp (D.mean_progress j (.inr (i,j)))).2
  have h := expect_le_expect (s := grid ι D.m) fun x hx => D.gap_step i j hx
  rw [expect_sub_distrib, ← Finset.mul_expect, expect_add_distrib, expect_add_distrib] at h
  have eq : ⟪v i, vector v (.inr (i,j))⟫ - ⟪v j, vector v (.inr (i,j))⟫ = d^2 := by
    rw [← inner_sub_left]
    simp only [vector,d,dist_eq_norm,real_inner_self_eq_norm_sq]
  have geo : ‖vector v (.inr (i,j))‖ = d := (dist_eq_norm _ _).symm
  rw [geo] at hi hj
  have cap : d ≤ 2*extent v := by
    rw [two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (norm_le_extent ..) (norm_le_extent ..))
  have hz : z ≤ lossBound v t := by
    rcases le_total z 0 with low | pos
    · exact low.trans (Real.sqrt_nonneg _)
    have ha : 0 ≤ a := expect_nonneg fun _ _ => D.pair_nonneg ..
    have hn : 0 ≤ lossBound v t := Real.sqrt_nonneg _
    have step : z ≤ d+t := by unfold z; linarith only [hn,ha]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    refine (mul_le_mul_of_nonneg_left step pos).trans ?_
    change _ ≤ 2*(d+t)*(_ + a + _) at h
    unfold err at hi hj
    unfold z
    linear_combination h/2 + hi/2 + hj/2 - eq +
      (d+t)*D.loss_avg i + (d+t)*D.loss_avg j + 10*t*cap + sq_nonneg t
  have pt : (𝔼 x ∈ grid ι D.m, |D.pair x i j - d|) ≤ d + t - a := by
    unfold a
    rw [← expect_const ne (d+t), ← expect_sub_distrib]
    refine expect_le_expect fun x _ => abs_le.mpr ?_
    have hp : D.pair x i j ≤ d+r.h := D.pair_le ..
    constructor <;> linarith only [hp,ht,D.spare]
  refine pt.trans ?_
  unfold z at hz
  unfold pairBound
  linarith only [hz]


/-- Charge distances only to the reference points in S. All sites still pay for displacement. -/
def bill (S : Finset ι) (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j ∈ S, |D.pair x i j - dist (v i) (v j)|

lemma loss_le_bill (S : Finset ι) (x : ι → ℕ) : (∑ i, D.loss x i) ≤ D.bill S x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma pair_le_bill (S : Finset ι) (x : ι → ℕ) (i j : ι) (hj : j ∈ S) :
    |D.pair x i j - dist (v i) (v j)| ≤ D.bill S x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => |D.pair x i k - dist (v i) (v k)|)
    (fun _ _ => abs_nonneg _) hj

lemma bill_avg (S : Finset ι) : (𝔼 x ∈ grid ι D.m, D.bill S x) ≤ billBound v S t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)

end Slab

end OAI.NumberTheory.Transcendence.Schanuel.Cube
