module
public import RH.Prices.WireGrid.Direct.DirectRead
public import RH.Prices.WireGrid.Direct.DirectFunding
public import RH.Prices.WireGrid.Direct.DirectSale
public import RH.Prices.WireGrid.First.ShiftMenu
public import RH.Prices.WireGrid.First.ShiftAmplify
import Mathlib.Tactic.Linarith

/-! Price each letter before forming words. For a sum of integer grades
use the same grouped row in all columns, including the inactive ones. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight Finset
open scoped Classical
namespace FiniteStock.Direct
open Shifts

variable {K I ι P T S U : Type} [Field K] [Fintype P] {d : Tariff K S}
  {χ : P → T → S} {c : ℝ} {x : Obj K T}

/-- Only the active column has a nonzero charge. -/
lemma active_columns (p : P) (active : Affordable d (Obj.map (χ p) x) c)
    (idle : ∀ q, q ≠ p → (1:Obj K S).Res (Obj.map (χ q) x)) :
    ColumnCosts d χ x c := by
  let fee q := if q = p then c else 0
  have each (q : P) (_ : q ∈ univ) : Affordable d (Obj.map (χ q) x) (fee q) := by
    by_cases e : q = p
    · simpa only [fee,e,ite_true] using active
    · unfold fee
      rw [ite_eq_right e]
      exact (Affordable.one d).change (idle q e)
  exact ⟨fee,by simp [fee],fun q => each q (mem_univ q)⟩

lemma place_columns (p : P) (g : U → T) (Y : Obj K U)
    (active : Affordable d (Obj.map (χ p ∘ g) Y) c)
    (idle : ∀ q, q ≠ p → ∃ z, χ q ∘ g = fun _ => z) :
    ColumnCosts d χ (Obj.map g Y) c := by
  refine active_columns p (by rw [Obj.map_map]; exact active) ?_
  intro q hq
  rw [Obj.map_map]
  exact pure_const _ _ (idle q hq)

variable [NumberField K] [TensorHeight.Rows K] {r : ℚ}

lemma word {D : Type*} {f : D → Obj K I} {cost : D → ℝ} (put : I → T)
    (each : ∀ i, Funded d χ r (Obj.map put (f i)) (cost i))
    (l : List D) : Funded d χ r (Obj.map put (l.map f).prod) (l.map cost).sum := by
  induction l with
  | nil => simpa using (Funded.one (K:=K) (d:=d) (χ:=χ) (r:=r))
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,map_mul,List.map_cons,List.sum_cons]
    exact (each x).mul ih

variable [Fintype ι] {n : ℕ} (t : Ticket K ι I n)

lemma reserve_room (q) (hq : q ∈ t.Q) :
    (t.b:ℝ)*(q.2+(t.τ:ℝ)/2) + t.r*(Reserve.cost q.1/total K) ≤
      (t.b:ℝ)*(q.2+(t.τ:ℝ)) := by
  have one : 1 ≤ total K := by rw [Reserve.total_eq,Reserve.count]; simp
  have bound : (Reserve.cost q.1:ℝ)/total K ≤ (Reserve.cost q.1:ℝ) :=
    div_le_self (Nat.cast_nonneg _) one
  have room : (t.r:ℝ)*Reserve.cost q.1 ≤ (t.b:ℝ)*((t.τ:ℝ)/2) := by
    exact_mod_cast t.enough q hq
  have h := (mul_le_mul_of_nonneg_left bound (Rat.cast_nonneg.mpr t.positive.le)).trans room
  linarith only [h]

set_option maxHeartbeats 750000 in
theorem letter (g : I → T) (read : Read t g d χ) (l : Chart.Letter I t.list n) :
    Funded d χ t.r (Obj.map g (t.table.tensor t.list l)) (t.table.cost t.list l) := by
  obtain ⟨p,idle,old,large,edges⟩ := read
  have fixed (z : ι → I) (q) (ne : q ≠ p) : ∃ o, χ q ∘ g ∘ z = fun _ => o := by
    obtain ⟨o,e⟩ := idle q ne
    exact ⟨o,funext fun j => congrFun e (z j)⟩
  rcases l with ⟨⟨q,hq⟩,j,i⟩ | ⟨x,y⟩
  · change Funded d χ t.r (Obj.map g (Obj.map (t.table.cell j i) q.1)) (q.2:ℝ)
    rw [Obj.map_map]
    rcases mem_insert.mp hq with rfl|input
    · obtain ⟨R,pay⟩ := sale_tap (d:=d) (g ∘ t.table.cell j i) (χ p) t.sale
        (fun y hy => old y hy j i)
      refine ⟨0,R,?_⟩
      intro a ha t' k nz
      obtain ⟨bill,rest⟩ := pay a ha t' k nz
      simpa only [mul_zero,sub_zero] using
        active_columns (χ:=χ) p bill (fun q h => rest _ (fixed _ q h))
    obtain ⟨w,hw,rfl⟩ := mem_image.mp input
    change Funded d χ t.r (Obj.map (g ∘ t.table.cell j i) (Obj.map t.a w.1))
      (((t.b:ℚ)*(w.2+t.τ):ℚ):ℝ)
    rw [Obj.map_map]
    push_cast
    exact of_reserve d χ w.1 _ (place_columns p _ _ (large w hw j i) (fixed _))
      (reserve_room t w hw)
  change Funded d χ t.r (Obj.map g (Raw.edge K x y (Fin 2)).obj) (t.table.wire x y:ℝ)
  have cost := place_columns (χ:=χ) p g (Raw.edge K x y (Fin 2)).obj
    (c:=(t.table.wire x y:ℝ)-t.r) (d:=d)
    (by rw [← Raw.map_obj,Raw.map_edge]; exact edges x y) idle
  rw [← Raw.map_obj,Raw.map_edge] at cost ⊢
  exact of_bit d χ _ _ (by linarith) cost

end FiniteStock.Direct

namespace FiniteStock.Shifts.Ticket
open Direct WireGrid Flow
variable {K ι I : Type} [Field K] [Fintype ι] [NumberField K] [TensorHeight.Rows K]
  {n : ℕ} (t : Ticket K ι I n)

theorem direct_funded [Fintype I] [Nonempty I] (previous : Cert (lhs t.test.list) (rhs t.test.list)) :
    ∃ h : ℕ, 0 < h ∧ ∃ W : Menu K I, Cert ((Menu.single (net K t.table.ends) (net_ne K _))^h) W ∧
      ∀ {T S P : Type} [Fintype P] (g : I → T) (d : Direct.Tariff K S) (χ : P → T → S),
        Direct.Read t g d χ → ∀ y ∈ W,
          Direct.Funded d χ t.r (Obj.map g y) (h*(t.table.L:ℝ)) := by
  obtain ⟨h,hh,W,old,words⟩ := Chart.menu ((t.table.rejection t.test _ _ _).mpr t.refuse) previous
    (bundle_floor t.a t.nonnegative t.scale t.slack (zero_le_one.trans t.cap) t.slack.le)
  refine ⟨h,hh,W,old,?_⟩
  intro T S P _ g d χ read y hy
  obtain ⟨_,w,rfl,cheap⟩ := words y hy
  exact (Direct.word g (Direct.letter t g read) w).more cheap.le

end FiniteStock.Shifts.Ticket
end
