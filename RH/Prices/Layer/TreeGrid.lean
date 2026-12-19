module
public import RH.Prices.Layer.TreeSlab

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Finset Tensor Tensor.WireGeometry
open scoped Classical BigOperators RealInnerProductSpace unitInterval
variable {ι : Type} [Fintype ι]
section Regularize

variable {X : Type} [PseudoMetricSpace X] {pay : Mesh ι X → Mesh ι X → Mesh ι X → Prop}

omit [Fintype ι] in
private lemma slab_halve {m n : ℕ} {p : ι → ℝ} {h : ι → ℕ} (k : ι) {g : Mesh ι X}
    (hg : Axis m n p (h + step k (h k)) g)
    {w : Mesh ι X} (hw : Layer pay g (fun x => g (x + step k (h k))) w) :
    Axis m n p h w := by
  intro i x hx
  let s := step k (h k)
  have bound (j) : (x + step i (h i) + s) j ≤ m + (h + s) j := by
    rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
    gcongr; exact hx j
  have hn : (0:ℝ) ≤ n := by positivity
  by_cases hik : i = k
  · subst i
    have hh : dist (w x) (w (x+s)) ≤ dist (g x) (g (x+s+s))/2 := by
      simpa only [dist_self,zero_div,zero_add,s] using hw.reversed x (x+s)
    refine (mul_le_mul_of_nonneg_left hh hn).trans ?_
    specialize hg k x
    rw [Pi.add_apply h _ k, step_self, step_add, ← add_assoc] at hg
    specialize hg bound
    push_cast at hg
    linear_combination hg / 2

  · specialize hg i
    simp only [Pi.add_apply h _ i, step_of_ne hik, add_zero] at hg
    have hh := hw.direct x (x + step i (h i))
    refine (mul_le_mul_of_nonneg_left hh hn).trans ?_
    have h0 := hg x (fun j => (Nat.le_add_right ..).trans (bound j))
    have h1 := hg (x+s)
    rw [add_right_comm] at h1
    linear_combination h0/2 + h1 bound /2

private lemma smoothMid_aux {m n l : ℕ} {p : ι → ℝ} {f g : Mesh ι X}
    {h : ι → ℕ} {ss : List (ι → ℕ)} (hl : Halves l h ss)
    (hf : Axis m n p (fun _ => l) f) (hw : History pay f ss g) :
    Axis m n p h g ∧ ∀ y ≤ h, Averaged pay l f (fun x => g (x+y)) := by
  induction hl generalizing g with
  | base =>
    rw [History] at hw
    subst g
    exact ⟨hf,fun y hy _ root _ => root y (mem_box.mpr hy)⟩
  | @move h ss i _ ih =>
    rw [History] at hw
    obtain ⟨u,hu,mid⟩ := hw
    obtain ⟨axis,H⟩ := ih hu
    refine ⟨slab_halve i axis mid,?_⟩
    intro y hy Q base move
    let s := step i (h i)
    have h1 := H y (hy.trans fun _ => Nat.le_add_right ..) Q base move
    have h2 := H (y + s) (add_le_add hy le_rfl) Q base move
    simp only [← add_assoc] at h2
    exact move _ _ _ h1 h2 (fun x => mid.fixed (x+y)) (mid.price y)

lemma smoothMid {m n l : ℕ} {p : ι → ℝ} {f g : Mesh ι X} {ss : List (ι → ℕ)}
    (hl : Halves l (fun _ => 1) ss) (hf : Axis m n p (fun _ => l) f)
    (hw : History pay f ss g) :
    Axis m n p (fun _ => 1) g ∧ Averaged pay l f g := by
  obtain ⟨hg,H⟩ := smoothMid_aux hl hf hw
  exact ⟨hg,by simpa using H 0 (fun _ => Nat.zero_le _)⟩

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [PseudoMetricSpace X] {pay : Mesh ι X → Mesh ι X → Mesh ι X → Prop} {r b : Batch} {v : ι → Vec}
variable {A : Boundary ι r → X}

private lemma Net.slab_walk (h : Net v A) (x y : ι → ℕ)
    (hy : x+y ∈ box ι (r.side+1)) :
    dist (A (anchor r x)) (A (anchor r (x+y))) ≤
      ∑ i, (y i : ℝ) * (r.h^2 * ‖v i‖ + stepError ι r) := by
  by_cases zero : y = 0
  · subst y; simp
  obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp zero
  let z := y - step i 1
  have eq : y = z + step i 1 := by
    ext j
    by_cases e : j = i
    · subst j; simp only [z,Pi.sub_apply,Pi.add_apply,step_self]; omega
    · simp [z,step_of_ne e]
  rw [eq, ← add_assoc] at hy
  have hz : x+z ∈ box ι (r.side+1) := mem_box.mpr (fun j => (Nat.le_add_right ..).trans (mem_box.mp hy j))
  have smaller : ∑ j, z j < ∑ j, y j := by
    conv_rhs => rw [eq]
    simp [sum_add_distrib,step]
  rw [eq, ← add_assoc]
  refine (dist_triangle _ (A (anchor r (x+z))) _).trans
    ((add_le_add (Net.slab_walk h x z hz) (h.edge _ _ hy)).trans_eq ?_)
  simp [add_mul, sum_add_distrib,step]
termination_by ∑ j, y j

private lemma Net.slab_axis (h : Net v A) (x : ι → ℕ) (i : ι) (d : ℕ)
    (hy : x + step i d ∈ box ι (r.side+1)) :
    dist (A (anchor r x)) (A (anchor r (x + step i d))) ≤ (d:ℝ) * r.h^2 * (‖v i‖+r.h) := by
  refine (h.slab_walk x _ hy).trans ?_
  have err : stepError ι r ≤ r.h^3 :=
    div_le_self (pow_pos r.hpos _).le (by simp)
  simp [step]
  linear_combination (d:ℝ)*err

private lemma Net.slab_aux (h : Net v A) {m l : ℕ}
    (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hd : ∃ d, l = d*b.n)
    (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ (l:ℝ)/(N r b))
    (vhi : (l:ℝ)/(N r b) ≤ r.h)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (m+l),
      dist (f x) (A (mark r b x)) ≤ (l/(N r b):ℝ) * (C*r.h))
    {ss : List (ι → ℕ)} (hl : Halves l (fun _ => 1) ss)
    (Z : SlabSamples f (A ∘ far r) ss (Frame.time r b) pay) :
    ∃ D : Slab v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ D.g = Z.g ∧ D.y = Z.y ∧ Averaged pay l f D.g := by
  have hn : (0:ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l:ℝ) / N r b
  have hq : 0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have in_box (x) (hx : x ∈ box ι (m+l)) :
      cell b.n x ∈ box ι (r.side+1) := by
    apply cell_box b.pos
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have er (x) (hx : x ∈ box ι (m+l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) :=
    ref_anchor _ (in_box x hx)
  obtain ⟨d,he⟩ := hd
  have hqd : q = (d:ℝ)*r.h^2 := by
    rw [show q = (l:ℝ) / N r b from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ b.pos_real.ne', div_eq_mul_inv,r.inv_side]
  have hax : Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    intro i x hx
    let y := x + step i l
    have hy : y ∈ box ι (m+l) := mem_box.mpr hx
    have hx0 : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy : dist (f x) (f y) ≤ q * (‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b : ℝ) * (q * (‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, show q = (l:ℝ) / N r b from rfl, mul_div_cancel₀ _ hn.ne']
    have ey : cell b.n y = cell b.n x + step i d := by
      unfold y
      rw [he, cell_step b.pos]
    have mem := in_box y hy
    rw [ey] at mem
    have hh : dist (A (mark r b x)) (A (mark r b y)) ≤ q * (‖v i‖+r.h) := by
      unfold mark
      rw [ey,hqd]
      exact h.slab_axis _ _ _ mem
    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack : 0 ≤ q*r.h*(1+4*extent v) := by positivity
    change ∀ x ∈ _, _ ≤ q * _ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0 + hh + hf y hy + slack
  let g := Z.g
  obtain ⟨hg,hs⟩ := smoothMid hl hax Z.rows
  refine ⟨⟨m,hm,hm2,g, A ∘ remote r, ?_, ?_, hg.fine, ?_, ?_, Z.y, Z.law⟩,rfl,rfl,rfl,rfl,hs⟩
  · unfold tol
    nlinarith only [mul_nonneg hr.le hc,mul_nonneg hr.le hw]
  · unfold tol
    linear_combination 2*r.h*hc + 2*r.hpos.le + 2*r.h*hw
  · intro x hx i
    have hx' : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz : z ∈ box ι (m+l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h * extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0 : dist (g x) (A (mark r b x)) ≤ r.h * (C+1+3*extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v w hu hv hw _ => by
          let a := A (mark r b x)
          have hh := hw x a
          dsimp [a] at hh
          linear_combination hh + hu/2 + hv/2)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x+y))) _).trans
      let u := cell b.n (x+y) - cell b.n x
      have hu : cell b.n x + u = cell b.n (x+y) :=
        funext fun j => Nat.add_sub_of_le (Nat.div_le_div_right (Nat.le_add_right ..))
      have hd : u ∈ box ι d := by
        refine mem_box.mpr fun j => Nat.sub_le_iff_le_add'.mpr ?_
        change (x j + y j) / b.n ≤ x j / b.n + d
        rw [← Nat.add_mul_div_right _ _ b.pos]
        exact Nat.div_le_div_right (Nat.add_le_add_left ((mem_box.mp hy j).trans_eq he) _)
      have close := h.travel (cell b.n x) u (by rw [hu]; exact in_box _ hz) hd
      rw [hu,← hqd] at close
      rw [dist_comm _ (A (mark r b x))]
      unfold mark
      refine (add_le_add (hf _ hz) close).trans ?_
      have h1 := vhi.trans r.h_le
      change q ≤ _ at h1 vhi
      linear_combination (C*r.h)*h1 + r.h*h1 + (extent v)*vhi + 2*r.h*hw

    calc
      _ ≤ r.h*(C+1+3*extent v) + (r.h^3 + r.h * extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (remote r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (remote r i))) _).trans
          (add_le_add (h.beam _ i) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  · intro i j
    have far_bound := sub_le_iff_le_add'.mp (abs_le.mp (h.beam (far r i) (.inl j))).2
    refine (mul_le_mul_of_nonneg_left far_bound hr.le).trans ?_
    simp only [far, remote, refPos, vector, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc, mul_comm r.h (r.n:ℝ), r.n_mul_h, one_mul]
    exact add_le_add le_rfl
      (mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le))

/-- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances.
-/
lemma Net.slab_lower (h : Net v A)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h^2*C)
    {ss : List (ι → ℕ)} (hl : Halves (L r b) (fun _ => 1) ss)
    (Z : SlabSamples f (A ∘ far r) ss (Frame.time r b) pay) :
    ∃ D : Slab v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ D.g = Z.g ∧ D.y = Z.y ∧ Averaged pay (L r b) f D.g := by
  refine h.slab_aux (l := L r b) (core_le ..) (core_twice ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_ hl Z
  rw [core_L, L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)

/-- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.slab_upper (h : Net v A) (b : Batch)
    {C : ℝ} (hc : 0 ≤ C)
    {ss : List (ι → ℕ)} (hl : Halves b.n (fun _ => 1) ss)
    (Z : SlabSamples (A ∘ mark r b) (A ∘ far r) ss (Frame.time r b) pay) :
    ∃ D : Slab v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ D.g = Z.g ∧ D.y = Z.y ∧ Averaged pay b.n (A ∘ mark r b) D.g := by
  refine h.slab_aux le_rfl (by omega) ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_ hl Z
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube

