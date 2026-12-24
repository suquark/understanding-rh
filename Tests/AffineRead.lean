import RH.Digits.Depth.BinaryDepthTable

/- A separate check of the common support point C = H₀(g,−1).
The main candidate uses the cheaper threshold-only argument. -/
namespace UniformDigits.BinaryDepth.AffineRead
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare BinaryProfile BinaryConvex BinaryCompute
open BinaryChoice (layout grid effective region)
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

def side (v : Params) (P : Point) : ℝ :=
  (v.B:ℝ)^5000 * ((BinaryChoice.grid v).g*P.1 - P.2)

theorem controller (v : Params) (P : Point) :
    side v P ≤ (atBase v.B v.precision_min).support P := by
  have a := (mul_le_mul_of_nonneg_left (le_abs_self P.1) (BinaryChoice.grid v).pos.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) (BinaryChoice.grid v).smallg)
  have b : (v.B:ℝ)^5000 ≤ (atBase v.B v.precision_min).E :=
    pow_le_pow_right₀ (base_one v.B v.precision_min) (by decide : 5000 ≤ 6000)
  unfold side BinarySquare.Profile.support
  refine (mul_le_mul_of_nonneg_left ?_ (H₀pos v.B v.precision_min)).trans
    (mul_le_mul_of_nonneg_right b (le_max_of_le_left (by positivity)))
  linarith only [a,abs_nonneg P.1,le_max_left (3*|P.1|) (-4*P.2),
    le_max_right (3*|P.1|) (-4*P.2)]

theorem upper_cell (v : Params) (S : Finset Plane) (j : Rank v) (hj : high v false j)
    (P : Point) : side v P ≤ (effective v S j).support (BinaryChoice.vec P) := by
  have kept : ¬omitted v j := fun h => h.2 hj
  rw [effective, ite_eq_right kept]
  unfold side
  by_cases h : region v j P
  · obtain ⟨hp,lo,_⟩ := BinaryChoice.in_bin v h (BinaryChoice.kept_middle v kept)
    have e := (BinaryChoice.valid_high v false ((BinaryChoice.valid v j).mpr kept)).mp hj
    exact (mul_nonpos_of_nonneg_of_nonpos (H₀pos _ v.precision_min)
      (sub_nonpos.mpr ((le_div_iff₀ hp).mp (e.trans lo)))).trans
      ((BinaryChoice.cell v S j).support_nonneg_apply _)
  have bound : 2 * (v.B:ℝ)^5000 ≤ (layout v).layout.Z := by
    let d := (layout v).layout
    calc
      _ ≤ d.B ^ (210*60) := by
        change _ ≤ (v.B:ℝ)^(210*60)
        linarith only [H₀pos _ v.precision_min,slack (base_ge v.B v.precision_min) 5000 (210*60) (by decide)]
      _ = d.M^60 := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ d.M_pos.le (le_mul_of_one_le_left d.M_pos.le d.digits) _
  have rad := max_le_iff.mp (BinaryChoice.radius_le_norm P)
  have x := ((mul_le_mul_of_nonneg_left (le_abs_self P.1) (BinaryChoice.grid v).pos.le).trans
    (mul_le_of_le_one_left (abs_nonneg _) (BinaryChoice.grid v).smallg)).trans rad.1
  have y := (neg_le_abs P.2).trans rad.2
  refine le_trans ?_ (BinaryChoice.external v S j P h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  rw [mul_assoc, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith only [x,y]) (H₀pos _ v.precision_min)

variable {E : Type} [Nonempty E] {V : View Plane E} {v : Params} {n : ℕ}
  (s : Fans v n V)

private theorem total {ι : Type} [Fintype ι] (f : ι → s.model.A)
    (h : ∀ i, (depth v.precision_min s.model).read (f i) (side v)) :
    (depth v.precision_min s.model).read (∑ i, f i) (side v) := by
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact s.model.zero _
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (depth v.precision_min s.model).add (h i) ih

theorem upper (i : Fin n) :
    (depth v.precision_min s.model).read (s.source.u i) (side v) := by
  unfold Sources.u Raw.portion
  refine total s _ ?_
  intro j
  split
  · rename_i h
    exact (depth v.precision_min s.model).weaken ((s.source.A i).held j)
      (upper_cell v (BinaryView.given v) j (not_not.mp h))
  · exact s.model.zero _

theorem inverse (i : Fin n) :
    (depth v.precision_min s.model).read (s.source.v i) (fun P => max (side v P) 0) := by
  refine (depth v.precision_min s.model).join ?_ ((depth v.precision_min s.model).centre _)
  rw [Sources.v,s.source.n.matrix]
  refine total s _ fun j => (depth v.precision_min s.model).mul
    ((depth v.precision_min s.model).weaken (s.source.n.held i j) (controller v))
    (upper s j) ?_
  intro P Q
  unfold side
  rw [Prod.fst_add, Prod.snd_add]
  exact le_of_eq (by ring)

theorem inverse_low (i : Fin n) :
    (depth v.precision_min s.model).on (s.source.v i)
      (fun P => (atBase v.B v.precision_min).core P ∧ P.2 ≤ (BinaryChoice.grid v).g/2*P.1) five := by
  refine Rules.restrict (inverse s i) fun P h => le_max_of_le_left ?_
  have hx : 1 ≤ P.1 := by linarith only [h.1.1,(atBase v.B v.precision_min).eta]
  have a := le_mul_of_one_le_right (BinaryChoice.grid v).pos.le hx
  have b : (BinaryChoice.grid v).g/2 ≤ (BinaryChoice.grid v).g*P.1-P.2 := by
    linarith only [a,h.2]
  exact (show 5 ≤ (v.B:ℝ)^5000*((BinaryChoice.grid v).g/2) by
    linarith only [H₀large v.B v.precision_min]).trans (mul_le_mul_of_nonneg_left b (H₀pos _ v.precision_min))

#print axioms inverse_low
end
end UniformDigits.BinaryDepth.AffineRead
