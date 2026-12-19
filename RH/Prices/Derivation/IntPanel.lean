module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Grid
public import RH.Prices.Height.Family
public import RH.Geometry.Grid.FitTable
public import RH.Prices.Supply.Feedback

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Cube OneTarget
open TensorHeight.Checked
open scoped Classical

namespace Certified.IntPanel

/-- Given the sign and rational square of x, compute ceil(m*x) by
integer square root, including both signs at an exact square. -/
def charge (m : ℕ) (neg : Bool) (q : ℚ) : ℤ :=
  let y := (m:ℚ)^2 * q
  let a := Nat.sqrt ⌊y⌋₊
  if neg then -(a:ℤ) else if (a:ℚ)^2 = y then a else a+1

theorem charge_eq {x : ℝ} (m : ℕ) (neg : Bool) (q : ℚ)
    (h : (q:ℝ) = x^2) (sign : if neg then x ≤ 0 else 0 ≤ x) :
    charge m neg q = ⌈(m:ℝ) * x⌉ := by
  let y := (m:ℚ)^2*q
  let a := Nat.sqrt ⌊y⌋₊
  have sq : (y:ℝ) = (m*|x|)^2 := by unfold y; push_cast; rw [h,mul_pow,sq_abs]
  have yn : 0 ≤ y := by exact_mod_cast show (0:ℝ) ≤ y by rw [sq]; positivity
  have lo : (a:ℚ)^2 ≤ y := le_trans (b:= (⌊y⌋₊:ℚ))
    (by rw [pow_two]; exact_mod_cast Nat.sqrt_le ⌊y⌋₊) (Nat.floor_le yn)
  have hi : y < ((a:ℚ)+1)^2 := lt_of_lt_of_le (Nat.lt_floor_add_one y)
    (by rw [pow_two]; exact_mod_cast (show ⌊y⌋₊+1 ≤ (a+1)*(a+1) from Nat.lt_succ_sqrt ⌊y⌋₊))
  have u : (y:ℝ) < ((a:ℝ)+1)^2 := by exact_mod_cast hi
  rw [sq] at u
  have right := (sq_lt_sq₀ (by positivity) (by positivity)).mp u
  symm
  apply Int.ceil_eq_iff.mpr
  change ((if neg then -(a:ℤ) else if (a:ℚ)^2 = y then a else a+1 : ℤ):ℝ) - 1 < _ ∧ _
  split at sign
  · rename_i hn
    simp only [charge,hn,ite_true,Int.cast_neg,Int.cast_natCast]
    have l : (a:ℝ)^2 ≤ (y:ℝ) := by exact_mod_cast lo
    rw [sq] at l
    have left := (sq_le_sq₀ (by positivity) (by positivity)).mp l
    rw [abs_of_nonpos sign] at left right
    change -(a:ℝ) - 1 < _ ∧ _ ≤ -(a:ℝ)
    constructor <;> linarith
  · rename_i hn
    rw [abs_of_nonneg sign] at right sq
    unfold charge
    simp only [ite_eq_right hn]
    change (((if (a:ℚ)^2 = y then a else a+1 : ℤ):ℝ) - 1 < _) ∧ _ ≤ ((if (a:ℚ)^2 = y then a else a+1 : ℤ):ℝ)
    split
    · rename_i he
      have e : (a:ℝ)^2 = (y:ℝ) := by exact_mod_cast he
      rw [sq] at e
      have same := (sq_eq_sq₀ (by positivity) (by positivity)).mp e
      push_cast
      constructor <;> linarith
    · rename_i he
      have l : (a:ℝ)^2 < (y:ℝ) := by exact_mod_cast lt_of_le_of_ne lo he
      rw [sq] at l
      have left := (sq_lt_sq₀ (by positivity) (by positivity)).mp l
      push_cast
      constructor <;> linarith

open Panel
variable {K S : Type} [Field K]

variable {I : Type} [Fintype I]
open GridApprox (Site gram gram_eq)
/-- Sum the distances of the requested sites to zero, rounding each one
up at denominator 16 times one more than the number of distinct sites. -/
def radial (u : I → Site) (J : Finset I) : ℚ :=
  let m := 16*(J.card+1)
  (∑ i ∈ J, (charge m false ((u i 0)^2 + (u i 1)^2) : ℚ) / m) + 1/8

omit [Fintype I] in
lemma radial_bounds (u : I → Site) (J : Finset I) :
    let R := ∑ i ∈ J, dist (Survey.site (u i)) 0
    R + 1/8 ≤ (radial u J:ℝ) ∧ (radial u J:ℝ) ≤ R + 3/16 := by
  let m := 16*(J.card+1)
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  let d := fun i => dist (Survey.site (u i)) 0
  let b := fun i => (↑(charge m false ((u i 0)^2+(u i 1)^2)) : ℝ) / m
  have hit (i : I) : d i ≤ b i ∧ b i ≤ d i + (m:ℝ)⁻¹ := by
    have sq : (((u i 0)^2 + (u i 1)^2:ℚ):ℝ) = d i ^ 2 := by
      rw [show d i = ‖Survey.site (u i)‖ from dist_zero_right _, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      push_cast
      rfl
    unfold b
    rw [charge_eq m false _ sq (by exact dist_nonneg),le_div_iff₀ hm,div_le_iff₀ hm,
       add_mul,inv_mul_cancel₀ hm.ne',mul_comm (d i)]
    exact ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩
  have rate : (J.card:ℝ)*(m:ℝ)⁻¹ ≤ 1/16 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm]
    unfold m
    push_cast
    linarith
  have hi := Finset.sum_le_sum (s:=J) (fun i _ => (hit i).2)
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] at hi
  have lo := Finset.sum_le_sum (s:=J) (fun i _ => (hit i).1)
  simp only [radial,Rat.cast_add,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_intCast,Rat.cast_one,Rat.cast_ofNat]
  change (∑ i ∈ J, d i) + 1/8 ≤ (∑ i ∈ J, b i) + 1/8 ∧
    (∑ i ∈ J, b i) + 1/8 ≤ (∑ i ∈ J, d i) + 3/16
  constructor <;> linarith only [hi,lo,rate]

def ref (r : Batch) (u : I → Site) : Boundary I r → Site
  | .inl x => fun k => ∑ i, ((x.val i:ℚ) / ((r.n*r.n : ℕ):ℚ)) * (u i k)
  | .inr (some (.inl i)) => fun k => (r.n:ℚ) * u i k
  | .inr (some (.inr (i,j))) => fun k => (r.n:ℚ) * (u i k - u j k)
  | .inr none => ![1,0]

theorem point (r : Batch) (u : I → Site) (i : Boundary I r) :
    Survey.site (ref r u i) = refPos r (Survey.site ∘ u) i := by
  rcases i with x | (_|i|⟨i,j⟩)
  · ext k
    simp [ref,Survey.site,refPos,pos,Batch.side]
  · ext k
    fin_cases k <;> simp [Survey.site,ref,refPos]
  · ext k
    simp [Survey.site,ref,refPos,vector]
  · ext k
    simp [Survey.site,ref,refPos,vector]

/-- Each row is computed from one finite object or from a pair of
rational coordinates. The three lists may have arbitrary input order. -/
noncomputable def list (r : Batch) (u : I → Site) (m : ℕ)
    (P : List (Boundary I r × Direction I)) (E : List (BP I (r.side+1) × I))
    (Q : List (Obj K I × ℚ)) : List (Panel.Row K (Boundary I r) ℤ) :=
  let edge (i j) := note (Raw.edge K i j (Fin 2)).obj
  let g := ref r u
  P.map (fun p => (edge p.1 (remote r p.2),1,charge m false (gram g p.1 (remote r p.2)))) ++
  P.map (fun p => (1,edge p.1 (remote r p.2),charge m true (gram g p.1 (remote r p.2)))) ++
  (E.map (fun p =>
    let i := Cube.anchor r p.1.val
    let j := Cube.anchor r (p.1.val + step p.2 1)
    (edge i j,1,charge m false (gram g i j))) ++
  Q.map (fun x => (note (Obj.map (far r) x.1),1,⌈(m:ℚ)*((r.n:ℚ)*x.2)⌉)))

theorem positive (r : Batch) (u : I → Site) (m : ℕ) (i j : Boundary I r) :
    charge m false (gram (ref r u) i j) =
        ⌈(m:ℝ) * dist (refPos r (Survey.site ∘ u) i) (refPos r (Survey.site ∘ u) j)⌉ := by
  refine charge_eq _ _ _ ?_ dist_nonneg
  rw [← point,← point]
  exact gram_eq _ _ _

theorem negative (r : Batch) (u : I → Site) (m : ℕ) (i j : Boundary I r) :
    charge m true (gram (ref r u) i j) =
        ⌈(m:ℝ) * -dist (refPos r (Survey.site ∘ u) i) (refPos r (Survey.site ∘ u) j)⌉ := by
  refine charge_eq _ _ _ ?_ (neg_nonpos.mpr dist_nonneg)
  rw [neg_sq,← point,← point]
  exact gram_eq _ _ _

theorem rat (r : Batch) (m : ℕ) (q : ℚ) :
    ⌈(m:ℚ)*((r.n:ℚ)*q)⌉ = ⌈(m:ℝ)*((r.n:ℝ)*(q:ℝ))⌉ := by
  have e := Int.ceil_eq_iff.mp (rfl : ⌈(m:ℚ)*((r.n:ℚ)*q)⌉ = _)
  symm
  apply Int.ceil_eq_iff.mpr
  exact_mod_cast e

set_option maxHeartbeats 750000 in
theorem list_eq (r : Batch) (u : I → Site) (m : ℕ)
    (c : Cube.Checked.HeldCase K I) (hu : c.v = Survey.site ∘ u) :
    list r u m Finset.univ.toList Finset.univ.toList c.charges =
      (comparisons (c.outline r)).map (capRow m) := by
  simp only [list,comparisons,Panel.rows,capRow,Cube.Checked.HeldCase.outline,
    Cube.Checked.HeldCase.finite_window,Cube.Checked.HeldCase.columns,
    List.map_append,List.map_map,Function.comp_def,List.append_assoc,hu,rat,positive,negative]

end Certified.IntPanel
