module
public import RH.Prices.WireGrid.Second.EndPower
public import RH.Prices.WireGrid.Second.EndQuotes
public import RH.Prices.WireGrid.Geometry.WireExclusion
public import RH.Prices.WireGrid.Geometry.WireBasic
public import RH.Prices.WireGrid.Cells.WireNet
import Mathlib.Tactic.Linarith

/-! Together in the same row, the output costs d diameters and
the fixed supplies cost at most dq/s. A comparison is therefore
incompatible with retaining the old caps. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Kit.LocalSheet.Coupling
open scoped Classical
namespace FiniteStock.Shifts.Second
open WireTicket WireGrid

variable {K ι I : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
  [Fintype ι] [Fintype I] {n : ℕ} {t : Ticket K ι I n} {A : Arms ι I}
  {X : ι → Plane} {f : I → Plane} {z : Slots ι n → Plane}
  {s d : ℕ} {q : ℚ} {V : Menu K (Base ι I)}

def position (R : Chart ι I n) (s : ℕ) (f : I → Plane) : Base ι I → Plane :=
  Sum.elim (contract s f) (fixed R f)

lemma actual_limits (enl : Enlarged t X) (placed : Placed X (t.r+1) t.table f z)
    (hs : t.b < s)
    (fit : ∀ x v, dist (contract s f x) (fixed t.table f v) ≤ (s:ℝ)⁻¹*(A.rho x v:ℝ)) :
    ∀ᶠ p in basic (allowedKit K), Holds (realFees t.Q) (p ∘ Obj.map X) →
      Limits t A id (p ∘ Obj.map (position t.table s f)) (s:ℝ)⁻¹ := by
  filter_upwards [Ticket.fixed_read enl placed (Nat.cast_lt.mpr hs),
    eventually_all.mpr fun x => eventually_all.mpr fun v =>
      WireUpper.basic_edge (allowedKit K) (contract s f x) (fixed t.table f v)] with p read edge ok
  have live : Limits t A (position t.table s f) p (s:ℝ)⁻¹ :=
    ⟨read ok, fun x v => (edge x v).trans_le (fit x v)⟩
  apply limits_iff.mpr
  intro j
  rw [Function.comp_apply,map_factor]
  exact limits_iff.mp live j

theorem excludes
    (cert : Cert (Menu.single (net K (Far.ends (univ : Finset (ι × ι)).toList
      (Sum.inr : Far.End ι → Base ι I))) (net_ne K _) ^ d) V)
    (hd : 0 < d) (enl : Enlarged t X) (placed : Placed X (t.r+1) t.table f z)
    (hs : t.b < s)
    (fit : ∀ x v, dist (contract s f x) (fixed t.table f v) ≤ (s:ℝ)⁻¹*(A.rho x v:ℝ))
    (gap : (q:ℝ)/s < ∑ e, diameter t.table f e)
    (ref : ∀ B : Rows K (Base ι I), ∀ᶠ p in B.rows, Limits t A id p (s:ℝ)⁻¹ →
      pay p V ≤ (d:ℝ)*((q:ℝ)/s)) :
    ∀ᶠ p in basic (allowedKit K), ¬ Holds (realFees t.Q) (p ∘ Obj.map X) := by
  by_contra often
  let F := basic (allowedKit K) ⊓
    Filter.principal {p | Holds (realFees t.Q) (p ∘ Obj.map X)}
  have sub : F ≤ basic (allowedKit K) := inf_le_left
  have live : F.NeBot := frequently_iff_neBot.mp often
  have selected : ∀ᶠ p in F, Holds (realFees t.Q) (p ∘ Obj.map X) :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  let g := position t.table s f
  let pull (p : Price K Plane) : Price K (Base ι I) := p ∘ Obj.map g
  have law : Sheet F id := smaller (WireUpper.basic_sheet (WireUpper.allowed K)) sub
  have cap : InsertRows.Bounded (F.map pull) := fun Y =>
    ⟨_,eventually_map.mpr ((bounded (allowedKit K) (Obj.map g Y)).filter_mono sub)⟩
  let B : Rows K (Base ι I) := ⟨_,inferInstance,(law.pull g).mapped,cap⟩
  have limits : ∀ᶠ p in B.rows, Limits t A id p (s:ℝ)⁻¹ := by
    apply eventually_map.mpr
    filter_upwards [selected,(actual_limits enl placed hs fit).filter_mono sub] with p ok h
    exact h ok
  have edge (i j : Base ι I) : ∀ᶠ p in B.rows, distTable p i j = dist (g i) (g j) := by
    apply eventually_map.mpr
    filter_upwards [(WireUpper.basic_edge (allowedKit K) (g i) (g j)).filter_mono sub] with p h
    exact (mapped (i:=g) p i j).trans h
  let l := Far.ends (univ : Finset (ι × ι)).toList (Sum.inr : Far.End ι → Base ι I)
  have hit : ∀ᶠ _p in B.rows, False := by
    filter_upwards [WireUpper.billed cert B,ref B,limits,net_price B l,
      eventually_all.mpr fun i => eventually_all.mpr (edge i)]
      with p lower upper read cost links
    have exactCost : p (net K l) = ∑ e, diameter t.table f e := by
      rw [cost,WireGrid.length]
      simp only [l,Far.ends,List.map_map,Function.comp_def,links,sum_map_toList]
      rfl
    have bad := lower.trans (upper read)
    change d * p (net K l) ≤ _ at bad
    rw [exactCost] at bad
    exact (mul_lt_mul_of_pos_left gap (Nat.cast_pos.mpr hd)).not_ge bad
  exact hit.exists.choose_spec


/-- The stored supply facts precede the comparison. The final implication
is used by the producer, never as an assumption of the finite rule. -/
theorem produce [Nonempty ι] (t : Ticket K ι I n) (enl : Enlarged t X)
    (placed : Placed X (t.r+1) t.table f z) :
    ∃ (A : Arms ι I) (q : ℚ) (d : ℕ) (V : Menu K (Base ι I)),
      0 < q ∧ 0 < d ∧ (∀ x y, t.r < t.table.wire x y) ∧
      t.table.L + (∑ e, A.bill t.table e) < (Fintype.card (ι × ι):ℚ)*q ∧
      Supply t.fixed A id V (d*q) ∧
      (Cert (Menu.single (net K (Far.ends (univ : Finset (ι × ι)).toList
        (Sum.inr : Far.End ι → Base ι I))) (net_ne K _) ^ d) V →
        ∀ᶠ p in basic (allowedKit K), ¬ Holds (realFees t.Q) (p ∘ Obj.map X)) := by
  let _ : Nonempty I := ⟨t.table.left (Classical.arbitrary _)⟩
  have links (x y) : t.r < t.table.wire x y := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    have h := placed.quote x y
    push_cast at h
    linarith only [h,show 0 ≤ dist (f x) (f y) from dist_nonneg]
  obtain ⟨s,A,q,hs,hq,room,fit,gap⟩ := choose_quotes placed t.scale
  obtain ⟨d,hd,V,stock,ref⟩ := power_table t A id hq (t.scale.trans hs) links
  exact ⟨A,q,d,V,hq,hd,links,room,stock,fun cert =>
    excludes cert hd enl placed hs fit gap ref⟩

end FiniteStock.Shifts.Second
end
