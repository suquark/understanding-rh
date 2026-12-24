-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Compatibility.H17Offers

/-! A scalar is one extra pure column. A bounded pure kernel carries
corrections directly from its input column to its output column. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s) {X Y : Type}

lemma cold_zero [Finite X] (L : Layout Plane X) {T : X → K} (h : L.Pure T)
    : ∀ᶠ a in d.requests Z, a.H (d.back (ticket L T)) = 0 := by
  filter_upwards [d.need_fee Z (Watch.paper_pure Z
    (Raw.of ((L.map (returnTo d.y)).map Subtype.val) T) ((h.map _).map _))] with a ⟨p,eq,cost⟩
  rw [PageData.H,eq,inUnits]
  change p (Raw.of ((L.map (returnTo d.y)).map Subtype.val) T).obj / (d.rate:ℝ) * log 2 = 0
  rw [cost,zero_div,zero_mul]

lemma top_order [Fintype X] (L : Layout Plane X) (T : X → K) :
    d.ord v (ticket L T) =
      WithZero.log (Finset.univ.sup fun i => v.val.reading (T i)) :=
  topOrder_of v.val (L.map (returnTo d.y)) T

lemma limited [Finite X] (L : Layout Plane X) {T : X → K} (nz : T ≠ 0)
    (hi : ∀ i, v.val.reading (T i) ≤ 1) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket L T) ≤ a.H (d.back (ticket L T)) + δ := by
  let := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  change T x ≠ 0 at hx
  let q := Finset.univ.sup (fun i => v.val.reading (T i))
  have pos : 0 < q := (show 0 < v.val.reading (T x) from
    bot_lt_iff_ne_bot.mpr (by simpa using hx)).trans_le
      (Finset.le_sup (f:=fun i => v.val.reading (T i)) (Finset.mem_univ x))
  have small : q ≤ 1 := Finset.sup_le (fun i _ => hi i)
  have lo : WithZero.log q ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log pos.ne',WithZero.exp_zero]
    exact small
  have up : d.amount v (ticket L T) ≤ 0 := by
    rw [amount,d.top_order]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast lo)
      (log_nonneg (by exact_mod_cast v.val.resPrime.property.one_le))
  filter_upwards [d.get Z v (ticket L T) (Raw.obj_ne.mpr nz) hd] with a h
  exact h.2.trans (add_le_add_left (add_le_of_nonpos_right up) _)

theorem scalar [Finite X] (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    {c : K} (hc : c ≠ 0) {k : ℤ} (ex : WithZero.log (v.val.reading c) = k)
    (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, |a.P v (ticket L (c • T)) -
      ((k:ℝ)*log v.val.resPrime.val + a.P v (ticket L T))| ≤ δ := by
  let J := Layout.subsingle Plane Unit
  let D : Unit → K := fun _ => c
  have eq : ticket J D * ticket L T = ticket L (c • T) := by
    change ((Raw.of J D).prod (Raw.of L T)).obj = (Raw.of L (c • T)).obj
    rw [Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd X Unit, fun _ _ _ h => h.2, fun _ => rfl⟩
  have hd' : D ≠ 0 := fun h => hc (congrFun h ())
  have e : d.amount v (ticket J D) = (k:ℝ)*log v.val.resPrime.val := by
    rw [amount,d.top_order]
    simp [D,ex]
  have small : 0 < δ/2 := by positivity
  filter_upwards [d.cold_zero Z J (J.pure_const c), d.get Z v (ticket J D) (Raw.obj_ne.mpr hd') small,
    d.product Z v (ticket J D) (ticket L T) (Raw.obj_ne.mpr hd') (Raw.obj_ne.mpr hT) small]
    with a free h pair
  rw [e,free] at h
  rw [eq] at pair
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp pair).1,h.1],
    by linarith only [(abs_le.mp pair).2,h.2]⟩

lemma act {i j k : Obj K Plane} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (b : Bool) (step : Depth.acts Z v.val (d.project i) (d.project j) (d.project k)
      (if b then Depth.price d.S else fun _ => 0))
    (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v i ≤ max (a.P v j) (a.P v k) + (if b then Depth.price d.S a.p else 0) + δ := by
  let u : Depth.Instruction Z d.S := ⟨v.val,d.project i,d.project j,d.project k,b,step⟩
  filter_upwards [d.need Z i hi,d.need Z j hj,d.need Z k hk,d.request Z u,
    d.size Z (show 0 < δ/3 by positivity)] with a x y z seen sl
  exact ((a.valid v).2.2 u seen rfl x y z).trans
    (add_le_add_right (by linarith only [sl] : 3*a.h ≤ δ) _)

theorem kernel [Fintype X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0)
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v.val.reading (f i) ≤ 1)
    (eq : ∀ y, U y = ∑ x, T x * f (x,y)) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, a.P v (ticket M U) ≤ a.P v (ticket L T) + δ := by
  have step : Depth.acts Z v.val (d.project (ticket M U)) (d.project (ticket L T))
      (d.project (ticket L T)) (fun _ => 0) := by
    have pure := hf.map (returnTo d.y)
    rw [Layout.map_prod] at pure
    intro G base
    have use := Depth.kernel Z v.val _ _ T f pure hi base
    rw [← funext eq] at use
    exact use
  have t : ticket L T ≠ 0 := Raw.obj_ne.mpr hT
  filter_upwards [d.act Z v (Raw.obj_ne.mpr hU) t t false step hd]
      with a bound
  simpa only [max_self,Bool.false_eq_true,ite_false,add_zero] using bound

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
end
