module
public import RH.Bounds.Lower.DemandWeightedJoin
public import RH.Bounds.Cold.PairedZero
public import RH.Bounds.Lower.DemandSingle
import RH.Digits.Labels.Representation
public import RH.Prices.Rules.Scale
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]
  {V W : View Plane E} {x : E → A} {s : ι → Finset Plane} {Y : E → k}

open Profile Read

lemma value_scale (B : Type) (g : Profile) {a : ℝ} (ha : 0 ≤ a) :
    value B (g.scale a) = a * value B g := by
  have h : (g.scale a).mass = a * g.mass := by
    apply (g.scale a).angular_eval.unique
    simpa only [show (⇑(g.scale a)) = (fun p => a * g p) from funext (g.scale_apply ha)]
      using g.angular_eval.scale a
  rw [value,value,h,mul_left_comm]

abbrev liveCenter (k : Type) [Field k] {E : Type} [Nonempty E] [Finite E] (V : View Plane E) :=
  Live.of V.center.layout (V.center.expand (1 : E → k)) (center_live V)

private lemma scaled_cost (A : Type) [Finite A] [Nonempty A] (s : Finset Plane)
    {a : ℝ} (ha : 0 ≤ a) : ∀ᶠ u in G,
    J.center (View.copies (s.image (a • ·)) (id : A → A)) u =
      a * ((Cell.hull s).width * log (Nat.card A)) := by
  have hw : (Cell.hull (s.image (a • ·))).width = a * (Cell.hull s).width := by
    rw [Cell.width_hull,Cell.width_hull,← Flat.width_image_smul _ ha,Finset.image_insert,smul_zero]
  rw [←mul_assoc,←hw]
  exact J.center_copies_width _ _

/-- Price added by reading the signal, less the price of the shares of zero. -/
abbrev readFee (V : View Plane E) (Y : E → k) (x : E → A) (s : ι → Finset Plane) (u : Ω) :=
  J.toFamily.seen (V.read x s) (Y ∘ Shares.base) u - J.toFamily.seen V Y u - J.baseline A s u

variable (hex : ∀ t : ι → Finset Plane, ∀ᶠ u in G, J.freshCost A t u = value A (mask t))
include hex

/-- The induction gives exact scaling of this baseline on all placements. -/
private lemma baseline_scale_of (s : ι → Finset Plane) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ u in G, J.baseline A (scaleSites s a) u = a * J.baseline A s u := by
  cases nonempty_fintype ι
  have h : total A (scaleSites s a) = a * total A s := by
    simp [total,scaleSites,span_image_smul _ ha,value_scale _ _ ha,
      finsum_eq_sum_of_fintype,Finset.mul_sum]
  filter_upwards [J.freshCost_eq A s,J.freshCost_eq A (scaleSites s a),
    hex s,hex (scaleSites s a)] with u l r p q
  rw [l] at p
  rw [r,h,show mask (scaleSites s a) = (mask s).scale a from mask_image_smul s ha,
    value_scale _ _ ha,← p] at q
  linarith only [q]

private lemma contract_read (hy : Y ≠ 0) (hv : V.Separates) (hx : V.Has 0 x)
    (s : ι → Finset Plane) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    ∀ᶠ u in G, J.readFee V Y x (scaleSites s a) u ≤ a * J.readFee V Y x s u := by
  let U := V.comap (Shares.base : Shares ι x → E)
  let W := (⊥ : View Plane E).read x s
  have mix := J.join_mix U W (fun _ => 0) id (Y ∘ Shares.base)
    (sub_nonneg.mpr hu) ha (sub_add_cancel ..)
  have eq : (1-a) • (fun _ : Plane => (0:Plane)) + a • (id : Plane → Plane) =
      (a • ·) := by ext; simp
  have e : U ⊔ W = V.read x s := by simp [U,W,View.read]
  rw [eq,View.map_id,e] at mix
  unfold U W at mix
  rw [← View.read_scaleSites,show (fun _ : Plane => (0:Plane)) = ((0:ℝ) • ·) by ext; simp,
    ← View.read_scaleSites] at mix
  filter_upwards [mix,J.held_price hy hv hx (s:=scaleSites s 0) Classical.ofNonempty
      (fun t ht => (eq_zero_of_mem_scale ht).symm ▸ hx),
    J.baseline_scale_of hex s ha,J.baseline_scale_of hex s (le_refl 0)] with u c l r z
  rw [l,z,zero_mul,add_zero] at c
  unfold readFee
  rw [r]
  linarith only [c]

/-- Copying a second signal to one contracted share adds the width fee.
This statement also applies to centered tensors with all coefficients one. -/
lemma contract_weighted (hy : Y ≠ 0) (hv : V.Separates) (hx : V.Has 0 x)
    {y : E → A} (hy0 : V.Has 0 y) (s : ι → Finset Plane) (i : ι)
    {a : ℝ} (ha : 0 ≤ a) (upper : a ≤ 1) :
    let U := V ⊔ View.copies (scaleSites s a i) y
    ∀ᶠ z in G, J.readFee U Y x (scaleSites s a) z ≤
      a * (J.readFee V Y x s z + a * ((Cell.hull (s i)).width * log (Nat.card A))) := by
  intro U
  have hsU : U.Separates := fun _ _ h => hv (fun t => (h t).1)
  have hr : (V.read x s).Has 0 (y ∘ Shares.base) := fun _ _ h => hy0 h.1
  filter_upwards [J.contract_read hex hy hsU (hx.mono le_sup_left) s ha upper,
    J.seen_order hv hy (show V ≤ U from le_sup_left),
    J.seen_join (axis_live (ι:=ι) x hy) (read_separates hv x s) hr (scaleSites s a i),
    J.scaled_cost A (s i) ha] with u c p q r
  refine c.trans (mul_le_mul_of_nonneg_left ?_ ha)
  unfold readFee U
  rw [View.sup_read,View.comap_copies]
  change J.center (View.copies (scaleSites s a i) (id:A → A)) u = _ at r
  rw [r] at q
  linarith only [q,p]

lemma weighted_baseline (hy : Y ≠ 0) (hv : V.Separates) (hx : V.Has 0 x)
    (s : ι → Finset Plane) :
    ∀ᶠ u in G, J.toFamily.seen V Y u + J.baseline A s u ≤
      J.toFamily.seen (V.read x s) (Y ∘ Shares.base) u := by
  have hV := (hv.expand_eq_zero _).not.mpr hy
  have hs := read_separates hv x s
  have hn := axis_live (ι:=ι) x hy
  have hR := (hs.expand_eq_zero _).not.mpr hn
  let B := (⊥ : View Plane Unit).read (fun _ => (0 : A)) s
  have rewrite (u : Ω) :
      J.toFamily.seen V Y u + J.baseline A s u =
      J.val u (Live.of V.layout (V.expand Y) hV) + J.val u (liveCenter k B) := by
    rw [baseline,J.fixed_center,Family.seen,J.toFamily.on_live _ _ hV]
  simp only [rewrite]
  simp only [Family.seen,J.toFamily.on_live _ _ hR,← le_sub_iff_add_le]
  apply J.closed.le (f:=.var (Live.of V.layout (V.expand Y) hV))
    (g:=.sub (.var (Live.of (V.read x s).layout ((V.read x s).expand (Y ∘ Shares.base)) hR))
        (.var (liveCenter k B)))
  intro δ hd
  let i : ι := Classical.ofNonempty
  let C := (Cell.hull (s i)).width * log (Nat.card A)
  let a := min 1 (δ / (1 + |C|))
  have ha : 0 < a := by unfold a; positivity
  have upper : a ≤ 1 := min_le_left ..
  have enough : a * C ≤ δ := by
    have le : C ≤ 1 + |C| := by linarith only [le_abs_self C]
    refine (mul_le_mul_of_nonneg_left le ha.le).trans ?_
    exact (le_div_iff₀ (by positivity : 0 < 1 + |C|)).mp (min_le_right ..)
  let U := V ⊔ View.copies (scaleSites s a i) x
  have hsU : U.Separates := fun _ _ h => hv (fun t => (h t).1)
  have hc : U.Has 0 x := hx.mono le_sup_left
  filter_upwards [J.contract_weighted hex hy hv hx hx s i ha.le upper,
    J.held_price hy hsU hc (s:=scaleSites s a) i
      (fun t ht => (View.has_copies ht x).mono le_sup_right)] with u c p
  have free : J.readFee U Y x (scaleSites s a) u = 0 := by
    unfold readFee
    rw [p]
    abel
  rw [free] at c
  have low := nonneg_of_mul_nonneg_right c ha
  have final : J.toFamily.seen V Y u + J.baseline A s u ≤
      J.toFamily.seen (V.read x s) (Y ∘ Shares.base) u + δ := by
    unfold readFee at low
    linarith only [low,enough]
  rw [rewrite,Family.seen,J.toFamily.on_live _ _ hR,← le_sub_iff_add_le,← sub_add_eq_add_sub] at final
  exact final

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
