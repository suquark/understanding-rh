module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.Lower.DemandCenter
public import RH.Coefficients.Wires.FireView
public import RH.Geometry.Sharing.Lanes.PaperLabel
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Flat.Cap
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

lemma restrict {x y : Live k Plane} (h : x.val.Res y.val) :
    ∀ᶠ u in G, b.val u y ≤ b.val u x := b.flat_local.restrict h

section
variable {K : Type} [Field K] (J : Ice G K)

lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The finite table records nats. Here the unit reference is the vertical bit.
The zero tensor is never charged a positive amount. -/
def score := bitsAt J.val

@[simp] lemma score_zero (u) : J.score u 0 = 0 := dite_eq_left rfl

lemma score_pos (u) {x : Obj K Plane} (h : x ≠ 0) :
    J.score u x = J.val u ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ / Real.log 2 :=
  dite_eq_right h

lemma score_nn (x : Obj K Plane) : ∀ᶠ u in G, 0 ≤ J.score u x := by
  obtain rfl|h := eq_or_ne x 0
  · exact Eventually.of_forall fun u => (J.score_zero u).ge
  simp only [score_pos _ _ h]
  exact (J.nn _).mono fun _ z => div_nonneg z logTwo.le

lemma score_price (L : Layout Plane E) (T : E → K) (nz : T ≠ 0) (u : Ω) :
    J.score u (Raw.of L T).obj * log 2 = J.toFamily.real L T u := by
  rw [J.score_pos u (Raw.obj_ne.mpr nz),div_mul_cancel₀ _ logTwo.ne',
    J.toFamily.on_live _ _ nz]
  rfl

/-- Joint interpolation comes from the already constructed residue family.
It is available before any lower estimate for prices of common letters. -/
theorem width_reading : Width.Reading (G.map J.score) where
  res := by
    intro x y h
    apply eventually_map.mpr
    by_cases hy : y = 0
    · rw [hy]
      simpa only [score_zero] using J.score_nn x
    let a : Live K Plane := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr (h.ne hy)⟩
    let b : Live K Plane := ⟨y,mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
    filter_upwards [J.restrict (x:=a) (y:=b) h] with u eq
    rw [J.score_pos u (h.ne hy),J.score_pos u hy]
    exact div_le_div_of_nonneg_right eq logTwo.le
  mul := by
    intro x y hx hy
    apply eventually_map.mpr
    let a : Live K Plane := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩
    let b : Live K Plane := ⟨y,mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
    filter_upwards [J.exact.mul a b] with u eq
    rw [J.score_pos u (mul_ne_zero hx hy),J.score_pos u hx,J.score_pos u hy,← add_div]
    exact congrArg (· / log 2) eq
  wire a b A _ _ δ hd := by
    apply eventually_map.mpr
    filter_upwards [J.channel a b A] with u e
    rw [J.score_pos u (Raw.edge_ne K a b A),div_mul_cancel₀ _ logTwo.ne']
    change |J.val u (link K a b A) - dist a b * log (Nat.card A)| ≤ δ
    rw [e,sub_self,abs_zero]
    exact hd.le
  mix x f g α β a' b' hab δ hd := by
    apply eventually_map.mpr
    by_cases h : x = 0
    · simp [h,hd.le]
    obtain ⟨r,rfl⟩ := x.exists_rep
    have nr := Raw.obj_ne.mp h
    have ln : 0 < log 2 := logTwo
    have ht : β ∈ Set.Icc (0:ℝ) 1 := ⟨b',by linarith only [a',hab]⟩
    filter_upwards [J.toFamily.convexWithin r.lay r.val nr f g ht (mul_pos hd ln)] with u e
    apply le_of_mul_le_mul_right _ ln
    rw [add_mul,add_mul,mul_assoc α,mul_assoc β,
      ← Raw.map_obj,← Raw.map_obj,← Raw.map_obj]
    simp only [Raw.map,J.score_price _ _ nr]
    rw [show α = 1 - β from eq_sub_of_add_eq hab]
    exact e

lemma score_mul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ u in G, J.score u (x*y) = J.score u x + J.score u y :=
  eventually_map.mp (J.width_reading.mul hx hy)

lemma score_pow {x : Obj K Plane} (hx : x ≠ 0) (n : ℕ) :
    ∀ᶠ u in G, J.score u (x^n) = n * J.score u x :=
  eventually_map.mp (J.width_reading.toProducts.power hx n)

lemma score_res {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ u in G, J.score u y ≤ J.score u x :=
  eventually_map.mp (J.width_reading.res h)

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
