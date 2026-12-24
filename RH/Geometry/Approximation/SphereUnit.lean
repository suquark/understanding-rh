module
public import RH.Geometry.Integration.Circle
public import RH.Geometry.Approximation.Hinge

/-! The spherical average of three positive parts and a constant
vanishes outside a disk. -/
@[expose] public noncomputable section
open Real Set Filter ArcCost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology RealInnerProductSpace

namespace SphereGrid

def Mean (f : Plane → ℝ) (m : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ z ∈ Ioo (0:ℝ) 1,
    Total 0 (2*π) (fun θ => f (point (root 1 z) θ)) (g z)) ∧
    Total 0 1 g (2*π*m)

namespace Mean
variable {f g : Plane → ℝ} {s t : ℝ}

lemma add (h : Mean f s) (k : Mean g t) : Mean (fun x => f x + g x) (s+t) := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  rw [Mean,mul_add]
  exact ⟨_,fun z i => (a z i).add (c z i),b.add d⟩

lemma sub (h : Mean f s) (k : Mean g t) : Mean (fun x => f x - g x) (s-t) := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := k
  rw [Mean,mul_sub]
  exact ⟨_,fun z i => (a z i).sub (c z i),b.sub d⟩

lemma mul (h : Mean f s) (c : ℝ) : Mean (fun x => c*f x) (c*s) := by
  obtain ⟨u,a,b⟩ := h
  rw [Mean,mul_left_comm (2*π)]
  exact ⟨_,fun z i => (a z i).scale c,b.scale c⟩

lemma const (c : ℝ) : Mean (fun _ => c) c := by
  have C (a d : ℝ) : Total 0 a (fun _ => d) (a*d) :=
    ⟨fun x => x*d, ∅, by fun_prop, fun x _ _ => by simpa using (hasDerivAt_id' x).mul_const d,
       by simp⟩
  exact ⟨fun _ => 2*π*c,fun _ _ => C _ _, by simpa using C 1 (2*π*c)⟩

lemma arc_zero : Total 0 1 (fun z => arc 0 (root 1 z)) (π/4) := by
  refine ⟨fun z => (z * root 1 z + arcsin z)/2, ∅, by unfold root; fun_prop, ?_, ?_⟩
  · intro z hz _
    have h := root_pos hz.1.le hz.2
    have e : root 1 z ^ 2 = 1 - z^2 := by simpa using root_sq hz.1.le hz.2.le
    have j := sin_der (hasDerivAt_id' z) h e
    change HasDerivAt _ (arc 0 (root 1 z)) z
    rw [arc,ite_eq_left h,zero_mul,sub_zero]
    rw [show root (root 1 z) 0 = root 1 z from by
      unfold root at *
      simp]
    convert (((hasDerivAt_id' z).mul (root_der hz.1.le hz.2)).add j).div_const 2 using 1
    field_simp
    nlinarith
  · simp [root]
    ring

def price (r a : ℝ) := (r-a)⁺ ^ 2 / (4*r)

lemma positive {a : ℝ} (ha : 0 ≤ a) (v : Plane) :
    Mean (fun u => (⟪v,u⟫-a)⁺) (price ‖v‖ a) := by
  by_cases h : v = 0
  · simpa [h,price,posPart_eq_zero.mpr (neg_nonpos.mpr ha)] using const 0
  have hv := norm_pos_iff.mpr h
  let p : Pair := ⟨v,-a⟩
  refine ⟨fun z => 2*charge p (root 1 z),fun z hz => ?_, ?_⟩
  · simpa only [p,Pair.mk_apply,sub_eq_add_neg] using
      charge_total (root_pos hz.1.le hz.2) (p:=p) (neg_nonpos.mpr ha)
  · have C : Total 0 1 (fun z => arc (a/‖v‖) (root 1 z)) (π/4 * (1-a/‖v‖)⁺^2) := by
      rcases ha.eq_or_lt with rfl|k
      · simpa [posPart_of_nonneg zero_le_one] using arc_zero
      exact arc_total (div_pos k hv) one_pos
    have eq : 1 - a / ‖v‖ = (‖v‖-a)/‖v‖ := by field_simp
    simp only [charge,p,neg_neg]
    convert C.scale (2*‖v‖) using 1
    · ext; ring
    · rw [eq,price]
      rcases le_total a ‖v‖ with l|l
      · rw [posPart_of_nonneg (sub_nonneg.mpr l),
          posPart_of_nonneg (div_nonneg (sub_nonneg.mpr l) hv.le)]
        field_simp
      rw [posPart_eq_zero.mpr (sub_nonpos.mpr l),
        posPart_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) hv.le)]
      simp

end Mean
def probe (d x : ℝ) := d - 3*x⁺ + 4*(x-d)⁺ - (x-2*d)⁺

def bump (d r : ℝ) :=
  if r ≤ d then d - 3*r/4 else (2*d-r)⁺^2/(4*r)

lemma bump_pos {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) : 0 ≤ bump d r := by
  unfold bump
  split
  · linarith
  · positivity

lemma bump_off {d r : ℝ} (hd : 0 < d) (hr : 2*d ≤ r) : bump d r = 0 := by
  rw [bump,ite_eq_right (by linarith : ¬r ≤ d),posPart_eq_zero.mpr (sub_nonpos.mpr hr)]
  simp

lemma eval {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) :
    d - 3 * Mean.price r 0 + 4 * Mean.price r d - Mean.price r (2*d) = bump d r := by
  unfold bump Mean.price
  simp only [sub_zero,posPart_of_nonneg hr]
  rcases hr.eq_or_lt with rfl|hr
  · simp [hd.le]
  rcases le_or_gt r d with h|h
  · rw [ite_eq_left h,posPart_eq_zero.mpr (sub_nonpos.mpr h),
      posPart_eq_zero.mpr (by linarith : r-2*d ≤ 0)]
    field_simp
    ring
  rw [ite_eq_right h.not_ge,posPart_of_nonneg (sub_nonneg.mpr h.le)]
  rcases le_total r (2*d) with e|e
  · rw [posPart_eq_zero.mpr (sub_nonpos.mpr e),posPart_of_nonneg (sub_nonneg.mpr e)]
    field_simp
    ring
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr e),posPart_of_nonneg (sub_nonneg.mpr e)]
  field_simp
  ring

theorem local_average (v : Plane) {d : ℝ} (hd : 0 < d) :
    Mean (fun u => probe d ⟪v,u⟫) (bump d ‖v‖) := by
  have p := ((Mean.const d).sub ((Mean.positive le_rfl v).mul 3))
  have k := (p.add ((Mean.positive hd.le v).mul 4)).sub (Mean.positive (by positivity : 0 ≤ 2*d) v)
  simpa only [probe,sub_zero,eval hd (norm_nonneg v)] using k

end SphereGrid
end
