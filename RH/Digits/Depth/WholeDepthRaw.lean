import RH.Digits.Fans.BinaryChoiceWall
import RH.Digits.Fans.BinaryConvexRanks
import RH.Digits.Increments.BinaryPriceStep
import RH.Digits.Depth.WeightDepthLeaves
import RH.Digits.Tables.WeightViewRaw
import RH.Digits.Fans.BinaryConvexSum

/-! The two input fans and the signed sum use only the assignments
of the current position. -/
namespace UniformDigits.Whole.RawDepth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open BinaryCompute (Params Rank Slot)
open Weight.Table (Raw rawTerms)
open BinaryChoice (bin grid)
open BinaryDepth
open BinaryConvex (pairRanks)
open scoped Classical
noncomputable section
set_option maxRecDepth 4000

variable {v : Params} {n : ℕ} {W : View Plane (Raw v n)}
variable (h : Weight.Table.rawView v n ≤ W)

def fans : Fans v n W where
  seed := Prod.fst
  observed := le_sup_left.trans h

abbrev Packet (W : View Plane (Raw v n)) (b : Bool) (l : Fin n) (i j : Rank v) :=
  Slice W (grid v) b (bin v i) (bin v j)
    (fun e : Raw v n => e.1.packet b l i)
    (fun e : Raw v n => e.1.packet b l j)

abbrev stored (v : Params) (b : Bool) (l : Fin n) (k : Slot v) (e : Raw v n) : ZMod 2 :=
  ((rawTerms v n).answer b k l e).f

private theorem cast_bit (x : ZMod 2) :
    ((if BinaryCompute.bit x then 1 else 0 : ℤ) : ZMod 2) = x := by
  rw [apply_ite (fun t : ℤ => (t : ZMod 2)), Int.cast_one, Int.cast_zero]
  exact BinaryCompute.field_bit x

def slot (b : Bool) (l : Fin n) (k : Slot v) :
    Packet W b l (pairRanks v b k).1 (pairRanks v b k).2 := by
  have hk : Weight.Table.records (Weight.Table.geo v b k)
      ((rawTerms v n).w b k l) ((rawTerms v n).t b k l) ≤ W :=
    fun _ _ _ a => (h a).2 b k l
  refine Slice.ofGeometry hk (BinaryChoice.selected v b _ _) ?_ ?_
  · intro p
    simp only [pairRanks,BinarySquare.Grid.sector]
    cases b
    · let f := BinaryChoice.fan v false (BinaryCompute.indices v k).1 (BinaryCompute.indices v k).2
      rw [←BinaryConvex.chosen_lo, ←BinaryConvex.chosen_hi]
      change (BinaryChoice.lo f * p.1 ≤ p.2 ∧ p.2 ≤ BinaryChoice.hi f * p.1) ↔
        BinaryChoice.lo (BinaryChoice.Order.reverse f) * p.1 ≤ -p.2 ∧
          -p.2 ≤ BinaryChoice.hi (BinaryChoice.Order.reverse f) * p.1
      rw [BinaryChoice.Order.reverse_lo _ (BinaryConvex.two v),
          BinaryChoice.Order.reverse_hi _ (BinaryConvex.two v), neg_mul, neg_mul,
          neg_le_neg_iff, neg_le_neg_iff, and_comm]
    · rw [←BinaryConvex.chosen_lo, ←BinaryConvex.chosen_hi]
      rfl
  · intro e
    let a := e.1.packet b l (pairRanks v b k).1
    let c := e.1.packet b l (pairRanks v b k).2
    cases b
    · exact (congrArg₂ (· * ·) (cast_bit c) (cast_bit a)).trans (mul_comm c a)
    · exact congrArg₂ (· * ·) (cast_bit a) (cast_bit c)

include h in
private theorem at_pair (b : Bool) (l : Fin n) (i j : Rank v) :
    ∃ c : Packet W b l i j, ∀ k, pairRanks v b k = (i,j) → c.w = stored v b l k := by
  by_cases pass : (grid v).pass b (bin v i) (bin v j)
  · obtain ⟨k,e⟩ := (BinaryConvex.pairRanks_range v b i j).mpr pass
    have a : (pairRanks v b k).1 = i := congrArg Prod.fst e
    have d : (pairRanks v b k).2 = j := congrArg Prod.snd e
    subst i j
    refine ⟨slot h b l k, ?_⟩
    intro k' he
    have same := BinaryConvex.pairRanks_injective v b (show pairRanks v b k' = pairRanks v b k from he)
    rw [same]
    rfl
  · refine ⟨Slice.omitted pass, ?_⟩
    intro k e
    exact (pass ((BinaryConvex.pairRanks_range v b i j).mp ⟨k,e⟩)).elim

include h in
theorem branch (b : Bool) :
    ∃ cuts : ∀ l i j, Packet W b l i j, ∀ l (e : Raw v n),
      (∑ i, ∑ j, (cuts l i j).w e) = ∑ k : Slot v, stored v b l k e := by
  choose cuts agree using at_pair h b
  refine ⟨cuts, ?_⟩
  intro l e
  exact BinaryConvex.reindex v b (fun i j => (cuts l i j).w e) (fun k => stored v b l k e)
    (fun i j no => congrFun ((cuts l i j).skip no) e)
    (fun k => congrFun (agree l _ _ k rfl) e)

theorem tables :
    ∃ t : Tables (fans h), t.selected = BinaryPrice.bit (rawTerms v n).o := by
  obtain ⟨pos,a⟩ := branch h true
  obtain ⟨neg,b⟩ := branch h false
  refine ⟨⟨pos,neg⟩, ?_⟩
  funext e i
  let j := e.1.π.symm i
  change (∑ x, ∑ y, (pos j x y).w e) - (∑ x, ∑ y, (neg i x y).w e) = _
  rw [a,b]
  change _ = ((rawTerms v n).o i e : ZMod 2)
  rw [Weight.Table.Terms.parity]
  change _ = (((∑ k : Slot v, ((rawTerms v n).answer true k j e).f) -
    (∑ k : Slot v, ((rawTerms v n).answer false k i e).f) : ℤ) : ZMod 2)
  rw [Int.cast_sub, Int.cast_sum, Int.cast_sum]

end
end UniformDigits.Whole.RawDepth
