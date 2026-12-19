module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Grid
public import RH.Geometry.Grid.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset Tensor Tensor.WireGeometry
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

namespace Frame

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

lemma n_mul_time (r b : Batch) : N r b * ((time r b):ℝ) = r.h :=
  mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')

/-- The same error estimate applies to an individual step and a difference of two steps. -/
def lossBound (v : ι → Vec) (t : ℝ) : ℝ :=
  Real.sqrt (t * (20 * extent v + 10*t + 4 * (extent v)^2))

def pairBound (v : ι → Vec) (t : ℝ) : ℝ := 3 * lossBound v t

def billBound (v : ι → Vec) (S : Finset ι) (t : ℝ) : ℝ :=
  (∑ _i : ι, lossBound v t) + ∑ _i : ι, ∑ _j ∈ S, pairBound v t

end Frame

/-! ## Discrete regularization

We have values on a fine grid and the prescribed midpoint rows. If the values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [PseudoMetricSpace X]

/-- Each coordinate passes through log₂(l) successive halvings. -/
def layers (ι : Type) [Fintype ι] (l : ℕ) := Fintype.card ι * Nat.log 2 l

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

/-- The head is the last displacement. All earlier moves lie in the tail. -/
inductive Halves (l : ℕ) : (ι → ℕ) → List (ι → ℕ) → Prop where
  | base : Halves l (fun _ => l) []
  | move {h : ι → ℕ} {ss : List (ι → ℕ)} (i : ι) :
      Halves l (h + step i (h i)) ss → Halves l h (step i (h i) :: ss)

/-- Run a pass at each dyadic scale. The last pass has step length a. -/
def passes (axes : List ι) : ℕ → ℕ → List (ι → ℕ)
  | _, 0 => []
  | a, k+1 => axes.map (fun i => step i a) ++ passes axes (2*a) k

omit [Fintype ι] in
private lemma one_pass {l a : ℕ} {ss : List (ι → ℕ)} (axes : List ι) (nd : axes.Nodup)
    (h : ι → ℕ) (small : ∀ i ∈ axes, h i = a)
    (prev : Halves l (fun i => if i ∈ axes then 2*a else h i) ss) :
    Halves l h (axes.map (fun i => step i a) ++ ss) := by
  induction axes generalizing h with
  | nil => simpa using prev
  | cons i js ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have hi := small i (by simp)
    let u := h + step i (h i)
    have small' : ∀ j ∈ js, u j = a := by
      intro j hj
      have e : j ≠ i := by rintro rfl; contradiction
      simp [u,step_of_ne e,small j (by simp [hj])]
    have eq : (fun j => if j ∈ js then 2*a else u j) =
        (fun j => if j ∈ i :: js then 2*a else h j) := by
      funext j
      by_cases he : j=i
      · subst j
        simp [ne,u,hi,two_mul]
      · simp [he,u,step_of_ne he]
    rw [← eq] at prev
    have q := Halves.move (h := h) i (ih nd u small' prev)
    rw [hi] at q
    exact q

omit [Fintype ι] in
lemma passes_spec (axes : List ι) (nd : axes.Nodup) (all : ∀ i, i ∈ axes) (a k : ℕ) :
    Halves (a * 2^k) (fun _ => a) (passes axes a k) ∧
    (passes axes a k).length = axes.length * k := by
  induction k generalizing a with
  | zero => simp [passes,Halves.base]
  | succ k ih =>
    obtain ⟨prev,len⟩ := ih (2*a)
    rw [passes]
    refine ⟨one_pass _ nd _ (fun _ _ => rfl) ?_,?_⟩
    · rw [show a * 2^(k+1) = 2*a * 2^k by ring]
      simpa [all] using prev
    · rw [List.length_append,List.length_map,len,Nat.mul_succ,add_comm]

def shifts (ι : Type) [Fintype ι] (l : ℕ) := passes (Finset.univ (α := ι)).toList 1 (Nat.log 2 l)

lemma schedule {l : ℕ} (hl : ∃ k : ℕ, l = 2^k) :
    Halves l (fun _ => 1) (shifts ι l) ∧ (shifts ι l).length = layers ι l := by
  obtain ⟨k,rfl⟩ := hl
  have p := passes_spec (Finset.univ (α := ι)).toList (Finset.nodup_toList _) (by simp) 1 k
  simpa [shifts,layers,Nat.log_pow (by decide : 1 < 2)] using p

lemma Axis.fine {m n : ℕ} {p : ι → ℝ} {g : Mesh ι X}
    (hg : Axis m n p (fun _ => 1) g)
    (x) (hx : x ∈ grid ι m) (i : ι) :
    n * dist (g x) (g (x + step i 1)) ≤ p i := by
  simpa using hg i x (fun j => Nat.le_succ_of_le (mem_box.mp (grid_unit_step hx i) j))

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [PseudoMetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

/-- Per-edge tolerance. A box path uses at most one edge per axis at each layer. -/
def stepError (ι : Type) [Fintype ι] (r : Batch) : ℝ :=
  r.h^3 / (Fintype.card ι + 1)

lemma stepError_pos (ι : Type) [Fintype ι] (r : Batch) : 0 < stepError ι r :=
  div_pos (pow_pos r.hpos _) (by positivity)

/-- Tests on the anchor edges and distances to the remote sites. -/
structure LocalNet (v : ι → Vec) (D : Boundary ι r → Boundary ι r → ℝ) : Prop where
  edge (x : ι → ℕ) (i : ι) (hx : x + step i 1 ∈ box ι (r.side+1)) :
    D (anchor r x) (anchor r (x + step i 1)) ≤ r.h^2 * ‖v i‖ + stepError ι r
  beam a k : |D a (remote r k) - dist (refPos r v a) (refPos r v (remote r k))| ≤ r.h^3

abbrev Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  LocalNet v (fun a b => dist (A a) (A b))

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

lemma Batch.sq_le (r : Batch) : r.h^2 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

lemma Batch.cube_le (r : Batch) : r.h^3 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

variable {A : Boundary ι r → X}

private lemma Net.walk (h : Net v A) (x y : ι → ℕ)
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
    ((add_le_add (Net.walk h x z hz) (h.edge _ _ hy)).trans_eq ?_)
  simp [add_mul, sum_add_distrib,step]
termination_by ∑ j, y j

lemma Net.travel (h : Net v A) (x y : ι → ℕ) {d : ℕ}
    (hy : x+y ∈ box ι (r.side+1)) (hd : y ∈ box ι d) :
    dist (A (anchor r x)) (A (anchor r (x+y))) ≤ (d:ℝ) * r.h^2 * (extent v + r.h) := by
  have err : (Fintype.card ι:ℝ)*stepError ι r ≤ r.h^3 := by
    unfold stepError
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [pow_pos r.hpos 3]
  refine (h.walk x y hy).trans ?_
  calc
    _ ≤ ∑ i, (d:ℝ) * (r.h^2 * ‖v i‖ + stepError ι r) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
        (add_nonneg (by positivity) (stepError_pos ..).le)
      exact_mod_cast mem_box.mp hd i
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,extent]
      linear_combination (d:ℝ)*err

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube
