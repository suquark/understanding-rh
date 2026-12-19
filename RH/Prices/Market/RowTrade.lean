module
public import RH.Prices.Market.RowOffer
public import RH.Prices.Market.RowCollapse
public import RH.Prices.Transit.FrontierRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

open Cube
open ShortFit.Batch (gridTensor grid_live)
variable {γ : ℝ} {w : Cube.Checked.Outline K} {D C Y : Menu K w.B}
  {d : Device K S w.B} [Finite S]

set_option maxHeartbeats 950000 in
theorem tracked [Fintype B]
    (sale : Offer K S γ) (h : Good w γ sale.tile sale.tests d)
    (off : TestsAt w γ D C Y) (f : w.B → B) :
    ∃ R : Program (Obj.map (Sum.map f id) (gridTensor d sale.tile))
      (d.J*((w.C:ℝ)*((1/2:ℝ)/total K) - d.N)),
      Upper Sum.inl d.J (Menu.map f C) (Menu.map f (Y * Menu.single w.pins w.live)) R := by
  obtain ⟨R,bill⟩ := grid_budget sale d h.binary f
  refine ⟨R,fun A => ?_⟩
  let i : B → B ⊕ d.X := Sum.inl
  let F := Sum.map f (id : d.X → d.X)
  have jp : (0:ℝ) ≤ d.J := Nat.cast_nonneg _
  obtain ⟨P,keep,case⟩ := window off A f
  rcases case with ⟨cl,near⟩ | far
  · obtain ⟨Q,_,ext,price⟩ := h.upper B f P cl (near.mono fun _ t => t.1)
    have move := pay_shift (A:=P) (B:=Q) (i:=i) (P:=Menu.map f C)
      (R:=Menu.map f Y) (δ:=γ-10) ext (by
        filter_upwards [near] with p v
        rw [pay_map,pay_map]
        exact v.2.2)
    have paid := bill Q 1 zero_le_one (by
      filter_upwards [price] with p cost
      simpa only [one_mul] using cost.2)
    refine ⟨Q,1 / (d.N:ℝ)*sale.slope,mul_nonneg (by positivity) sale.nonneg,
      keep.then (leads (i:=i) ext),paid.raise le_rfl ?_⟩
    filter_upwards [move,price,pay_pins (w:=w) Q (i ∘ f) Y] with p fee bound pin
    simp only [pay_map,mapped_twice,one_mul] at fee ⊢
    rw [pin]
    have small : p (Obj.map F d.scaffold.obj) ≤ d.J * p (Obj.map (i ∘ f) w.pins) := bound.1
    refine (add_le_add small le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [fee]) jp
  · let k := shrink (w:=w) (d:=d) f
    let Q := viewed P k
    obtain ⟨scaf,free⟩ := collapse h.binary f P
    have track : ∀ᶠ a in Q.rows, ∀ j, ∀ W ∈ sale.tests, a (Obj.map F (d.place j W.1)) = 0 := by
      apply eventually_all.mpr
      intro j
      exact (eventually_all_finite sale.tests.finite_toSet).mpr fun W _ => free j W.1
    have mark : ∀ᶠ a in Q.rows, ∀ j, label (a ∘ Obj.map F) (Sum.inr ∘ d.tile j) = 0 := by
      refine eventually_all.mpr fun j => ?_
      have eq := free j (Raw.label K (id : S → S) (Fin 2)).obj
      rw [Device.place,← Raw.map_obj,Raw.map_label,Function.comp_id] at eq
      exact eq
    have paid := bill Q 0 le_rfl (by
      filter_upwards [track,mark] with p v g
      refine ⟨fun _ => 0,by simp,fun j x hx => ?_⟩
      change (d.N:ℝ) * (p (Obj.map F (d.place j x.1)) + label (p ∘ Obj.map F)
        (Sum.inr ∘ d.tile j)) ≤ _ + 0
      rw [v _ _ hx,g]
      simp)
    have fe : ∀ᶠ p in Q.rows, let y := p ∘ Obj.map (i ∘ f)
        pay y C + w.C * label y id ≤ pay y Y := by
      apply eventually_map.mpr
      filter_upwards [far] with p v
      rw [mapped_twice,show k ∘ (i ∘ f) = f from rfl]
      exact v.2
    simp only [zero_div,zero_mul,add_zero] at paid
    have move := retract (i:=i) (k:=k) P (fun _ => rfl)
    refine ⟨Q,0,le_rfl,keep.then move,paid.raise le_rfl ?_⟩
    filter_upwards [fe,scaf,pay_pins (w:=w) Q (i ∘ f) Y,
      Q.laws.nonneg (Obj.map (i ∘ f) w.pins)] with p fee bound pin nonneg
    simp only [pay_map,mapped_twice]
    rw [pin]
    refine bound.trans ?_
    rw [mul_comm (w.C:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      change pay (p ∘ Obj.map (i ∘ f)) C + w.C * label (p ∘ Obj.map (i ∘ f)) id ≤ _ at fee
      change 0 ≤ p (Obj.map (i ∘ f) w.pins) at nonneg
      change w.C * label (p ∘ Obj.map (i ∘ f)) id ≤ _
      linarith only [fee,nonneg]) jp

theorem trade (sale : Offer K S γ)
    (off : TestsAt w γ D C Y)
    (supply : ∀ t : ℕ, ∃ d : Device K S w.B, t < d.N ∧ Good w γ sale.tile sale.tests d) :
    Menu.R (D * Menu.single w.pins w.live) (Y * Menu.single w.pins w.live) := by
  intro T ft nt f x hx m s z rel c e hc he
  let := Fintype.ofFinite T
  obtain ⟨r,rfl⟩ := z.exists_rep
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero] at rel ⊢
    exact CertifiedSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_one.mpr rfl), rel⟩
      c e hc he
  by_cases hz : r.obj = 0
  · rw [hz]
    exact CertifiedSpan.zero _ c e hc he
  have hs := left_ne_zero_of_mul (rel.ne hz)
  let k := Request.needed r c e
  let cap := Reserve.cap (Menu.map f C)
  obtain ⟨d,nd,h⟩ := supply (ShortFit.Batch.depth k m (Reserve.count K) (Reserve.cost s) cap w.C)
  obtain ⟨R,hi⟩ := tracked sale h off f
  have live : Obj.map (Sum.map f id) (gridTensor d sale.tile) ≠ 0 := by
    simpa using grid_live d sale.live
  apply of_grid _ _ _ _ (Set.mem_image_of_mem _ hx) r rel hc he hm hs
    Sum.inl_injective d.Jpos live R hi (grounded h sale.live off f)
  rw [Reserve.total_eq]
  exact ShortFit.Batch.depth_room hm (Nat.succ_pos _) nd
end FiniteStock
