module
public import RH.Geometry.Approximation.SphereUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
open Real Set Filter ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology RealInnerProductSpace

namespace SphereGrid

def av (n : ℕ) (f : ℕ → ℝ) := (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i

def cut (a : ℝ) (n i : ℕ) := (a/n)*(i:ℝ)

lemma piece {n i : ℕ} (hi : i < n) {a : ℝ} (ha : 0 < a) :
    0 ≤ cut a n i ∧ cut a n i < cut a n (i+1) ∧ cut a n (i+1) ≤ a := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hu : 0 < a/n := div_pos ha hn
  unfold cut
  refine ⟨by positivity,mul_lt_mul_of_pos_left (by norm_cast;omega) hu,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)) hu.le)
  rw [div_mul_cancel₀ _ hn.ne']

lemma mesh_upper {n : ℕ} {a v : ℝ} (ha : 0 < a) (hn : 0 < n)
    {f : ℝ → ℝ} {x : ℕ → ℝ} (u : Total 0 a f v)
    (h : ∀ i, i < n → ∀ s ∈ Ioo (cut a n i) (cut a n (i+1)), f s ≤ x i) :
    v ≤ a * av n x := by
  obtain ⟨P,E,hc,hd,rfl⟩ := u
  have b : ∀ i ∈ Finset.range n, P (cut a n (i+1)) - P (cut a n i) ≤ (a/n)*x i := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    obtain ⟨hl,hm,hr⟩ := piece hi' ha
    have k := climb (P:=fun s => s*x i - P s) (f:=fun s => x i - f s)
      E hm.le ((continuousOn_id.mul continuousOn_const).sub
        (hc.mono (Icc_subset_Icc hl hr)))
      (fun s hs ne => by
        have D : HasDerivAt (fun y => y*x i) (x i) s := by
          simpa only [one_mul] using (hasDerivAt_id' s).mul_const (x i)
        exact D.sub (hd s ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩ ne))
      (fun s hs => sub_nonneg.mpr (h _ hi' _ hs))
    have d : cut a n (i+1) = cut a n i + a/n := by unfold cut; push_cast;ring
    rw [d] at k ⊢
    linarith
  have s := Finset.sum_le_sum b
  rw [Finset.sum_range_sub (fun i => P (cut a n i)),←Finset.mul_sum] at s
  have eq : cut a n n = a := div_mul_cancel₀ a (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [eq,show cut a n 0 = 0 by simp [cut],av,div_eq_mul_inv,mul_assoc] using s

def unit (z θ : ℝ) := point (root 1 z) θ

lemma unit_norm (z θ : ℝ) : ‖unit z θ‖ ≤ 1 := by
  rw [unit,point_norm,root,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_iff).mpr
  exact ⟨zero_le_one,by linarith [sq_nonneg z]⟩

def mid (a : ℝ) (n i : ℕ) := (cut a n i + cut a n (i+1))/2

/-- Round each coordinate toward zero. This keeps the projected
direction in the unit disk, including points next to a pole. -/
def snap (n : ℕ) (x : ℝ) : ℝ :=
  (if x < 0 then -1 else 1) * ((⌊|x| * n⌋₊:ℝ)/n)

lemma snap_bounds {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |snap n x| ≤ |x| ∧ |x-snap n x| ≤ 1/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have lo := (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity : 0 ≤ |x| * (n:ℝ)))
  have hi : |x| - (⌊|x| * n⌋₊:ℝ)/n ≤ 1/n := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hn',add_comm]
    exact (Nat.lt_floor_add_one _).le
  unfold snap
  have hp : 0 ≤ (⌊|x| * n⌋₊:ℝ)/n := by positivity
  have p := (show 0 < 1/(n:ℝ) by positivity)
  split <;> constructor <;> rw [abs_le] <;> simp only [one_mul,neg_one_mul]
    <;> grind

def middle (n i j : ℕ) : Plane := unit (mid 1 n i) (mid (2*π) n j)

def node (n i j : ℕ) : Plane :=
  !₂[snap n (middle n i j 0),snap n (middle n i j 1)]

lemma node_bounds {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    ‖node n i j‖ ≤ 1 ∧ ‖middle n i j - node n i j‖ ≤ 2/n := by
  have a := snap_bounds hn (middle n i j 0)
  have b := snap_bounds hn (middle n i j 1)
  constructor
  · refine le_trans ?_ (unit_norm (mid 1 n i) (mid (2*π) n j))
    change ‖node n i j‖ ≤ ‖middle n i j‖
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simpa [node] using add_le_add (sq_le_sq.mpr a.1) (sq_le_sq.mpr b.1)
  apply le_of_sq_le_sq _ (by positivity)
  have small {x : ℝ} (h : |x| ≤ 1/n) : x^2 ≤ (1/(n:ℝ))^2 :=
    sq_le_sq.mpr (h.trans (le_abs_self _))
  have h := (add_le_add (small a.2) (small b.2)).trans
    (show (1/(n:ℝ))^2+(1/(n:ℝ))^2 ≤ (2/(n:ℝ))^2 by
      rw [show 2/(n:ℝ) = 2 * (1/n) by ring]
      nlinarith [sq_nonneg (1/(n:ℝ))])
  simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,node] using h

def table (n : ℕ) (f : Plane → ℝ) : ℝ :=
  av n fun i => av n fun j => f (node n i j)

def Fine (n : ℕ) (δ : ℝ) : Prop :=
  ∀ i, i < n → ∀ j, j < n → ∀ z ∈ Ioo (cut 1 n i) (cut 1 n (i+1)),
    ∀ θ ∈ Ioo (cut (2*π) n j) (cut (2*π) n (j+1)),
      ‖unit z θ - node n i j‖ ≤ δ

lemma close_sample {δ z y θ x : ℝ} (he : 0 < δ)
    (hy : 0 ≤ y) (hz : y ≤ z) (hu : z ≤ 1)
    (h : z-y ≤ δ^2/32) (l : |θ-x| ≤ δ/4) :
    ‖unit z θ - unit y x‖ ≤ δ := by
  have a := hy.trans hz
  have i := hz.trans hu
  have xp := Real.sqrt_nonneg (1^2 - z^2)
  have yp := Real.sqrt_nonneg (1^2 - y^2)
  have m : root 1 z ≤ root 1 y := Real.sqrt_le_sqrt (by nlinarith)
  have e := root_sq a hu
  have g := root_sq hy i
  have v : |root 1 z - root 1 y| ≤ δ/4 := by
    rw [abs_of_nonpos (sub_nonpos.mpr m)]
    have z₀ := mul_nonneg (show 0 ≤ root 1 z from xp) (sub_nonneg.mpr m)
    have y₀ := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2-z-y by linarith)
    nlinarith only [h,e,g,z₀,y₀,he]
  have c : |root 1 y| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ root 1 y from yp)]
    nlinarith [sq_nonneg y]
  have w {f p : ℝ} (hf : |f| ≤ 1) (hp : |f-p| ≤ |θ-x|) :
      (root 1 z*f - root 1 y*p)^2 ≤ (δ/2)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by positivity : 0 < δ / 2)]
    refine (abs_sub_le _ (root 1 y*f) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    have q := mul_le_mul v hf (abs_nonneg _) (by positivity)
    have j := mul_le_mul c (hp.trans l) (abs_nonneg _) zero_le_one
    linarith
  have l₁ := w (abs_cos_le_one θ) (abs_cos_sub_cos_le θ x)
  have l₂ := w (abs_sin_le_one θ) (abs_sin_sub_sin_le θ x)
  apply le_of_sq_le_sq _ he.le
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [unit,point]
  exact (add_le_add l₁ l₂).trans (by nlinarith [sq_nonneg δ] :
       (δ/2)^2+(δ/2)^2 ≤ δ^2)

/-- In the notation of the paper, taking δ = η/(8*M) gives N ≥ (128*M/η)^2. -/
lemma quadrature {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    {n : ℕ} (hn : (16/δ)^2 ≤ n) : 0 < n ∧ Fine n δ := by
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have np := Nat.cast_pos.mp hp
  have width : 1/(n:ℝ) ≤ δ^2/256 := by
    field_simp at hn ⊢
    linarith
  have w : 1/(n:ℝ) ≤ δ/256 :=
    width.trans (by nlinarith)
  have turn : 2*π/n ≤ δ/2/4 := by
    refine (div_le_div_of_nonneg_right
      (show 2*π ≤ 8 by linarith [Real.pi_le_four]) hp.le).trans ?_
    rw [show 8/(n:ℝ) = 8*(1/n) by ring]
    linarith only [w,hδ]
  refine ⟨np,?_⟩
  intro i hi j hj z hz θ hθ
  have small (v : ℝ) (k : ℕ) {x : ℝ} (h : x ∈ Ioo (cut v n k) (cut v n (k+1))) :
      |x-mid v n k| ≤ v/n := by
    obtain ⟨l,r⟩ := h
    unfold mid cut at *
    push_cast at *
    rw [abs_le]; constructor <;> linarith
  have θb := (small _ _ hθ).trans turn
  have b := abs_le.mp ((small _ _ hz).trans
    (show 1/(n:ℝ) ≤ (δ/2)^2/32 by nlinarith only [width,sq_nonneg δ]))
  obtain ⟨a₁,a₂,a₃⟩ := piece hi zero_lt_one
  have y : 0 ≤ mid 1 n i ∧ mid 1 n i ≤ 1 := by unfold mid; constructor <;> linarith
  have h : ‖unit z θ - middle n i j‖ ≤ δ/2 := by
    rcases le_total (mid 1 n i) z with e|e
    · exact close_sample (half_pos hδ) y.1 e (hz.2.le.trans a₃) b.2 θb
    rw [norm_sub_rev]
    exact close_sample (half_pos hδ) (a₁.trans hz.1.le) e y.2 (by linarith only [b])
      ((abs_sub_comm ..).le.trans θb)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (middle n i j) _).trans ?_
  have r := (node_bounds np i j).2
  rw [show 2/(n:ℝ) = 2*(1/n) by ring] at r
  linarith only [h,r,w,hδ]

lemma Fine.lower {n : ℕ} {δ s : ℝ} (m : Fine n δ) (hn : 0 < n)
    {f g : Plane → ℝ} (hf : Mean f s)
    (h : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u-v‖ ≤ δ → f u ≤ g v) :
    s ≤ table n g := by
  obtain ⟨G,a,b⟩ := hf
  have p : 0 < 2*π := by positivity
  have r := mesh_upper zero_lt_one hn (x:=fun i =>
    2*π * av n (fun j => g (node n i j))) b
  have l : 2*π*s ≤ 1 * (2*π * table n g) := by
    rw [table,av,mul_left_comm (2*π) _ (∑ _ ∈ _, _),Finset.mul_sum]
    refine r ?_
    intro i hi z hz
    obtain ⟨ql,_,qr⟩ := piece hi zero_lt_one
    exact mesh_upper p hn (a z ⟨ql.trans_lt hz.1,hz.2.trans_le qr⟩)
      (fun j hj θ hθ => h _ _ (unit_norm ..) (node_bounds hn i j).1 (m i hi j hj z hz θ hθ))
  rw [one_mul] at l
  exact le_of_mul_le_mul_left l p

end SphereGrid
end
