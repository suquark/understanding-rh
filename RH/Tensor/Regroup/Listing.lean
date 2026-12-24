module
public import RH.Tensor.Regroup.Requests

/-! The single grant row is just the ordered-rank row. Each displayed tuple
pays four ordinary tickets, an individual history name pays one. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open scoped Classical
open Codec

variable {K P : Type} {B H : ℕ} (near : P → Fin 3 → P)

abbrev Bill (K P : Type) (B : ℕ) := Coord K P B ⊕ Unit

def threshold : Bill K P B → Bool := Sum.elim limit (fun _ => false)
def error (p : Prop) : Unit → ℤ := fun _ => if p then 0 else 1
def extra (v : Pair K P B) : Coord K P B → ℤ := ∑ j, ticket (neighbor near v j)

def requestFee (u : Req K P B) : Bill K P B → ℤ :=
  Sum.elim (ticket (basic u) + (active u).elim 0 (extra near)) 0

variable [LinearOrder P] {m : Multiset (Req K P B)} {z : Multiset (Grant K P B)}

def rowFee (H : ℕ) (x : Grant K P B) : Bill K P B → ℤ :=
  Sum.elim (reserve H x) (error (Allowed x))

def Billed (H : ℕ) (m : Multiset (Req K P B)) (z : Multiset (Grant K P B)) : Prop :=
  ∀ d, (m.map (requestFee near)).sum d + (z.map (rowFee H)).sum d ≤ (threshold d).toNat

omit [LinearOrder P] in
private theorem display_sum (m : Multiset (Req K P B)) :
    (m.map (requestFee near)).sum = Sum.elim ((raised near m).map ticket).sum 0 := by
  induction m using Multiset.induction_on with
  | empty => funext d; cases d <;> simp [raised,requests]
  | cons x m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    funext d
    rcases d with d|d
    · rcases x with y|v
      · have he : requests (Sum.inl y ::ₘ m) = requests m :=
          Multiset.filterMap_cons_none _ _ rfl
        simp [raised,he,requestFee,active]
      · have he : requests (Sum.inr v ::ₘ m) = v ::ₘ requests m :=
          Multiset.filterMap_cons_some _ _ _ rfl
        simp [raised,he,requestFee,active,extra,Multiset.sum_tab]
        ac_rfl
    · simp [requestFee]

private theorem rows_sum (z : Multiset (Grant K P B)) :
    (z.map (rowFee H)).sum = Sum.elim (z.map (reserve H)).sum
      (z.map (fun x => error (Allowed x))).sum := by
  induction z using Multiset.induction_on with
  | empty => funext d; cases d <;> rfl
  | cons x z ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih]
    funext d; cases d <;> rfl

private theorem bad (z : Multiset (Grant K P B)) :
    0 ≤ (z.map (fun x => error (Allowed x))).sum () ∧
    ((z.map (fun x => error (Allowed x))).sum () ≤ 0 ↔ ∀ x ∈ z, Allowed x) := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Multiset.forall_mem_cons]
    by_cases e : Allowed a
    · simp only [error,e,ite_true,zero_add,true_and]; exact ih
    · simp only [error,e,ite_false,false_and,iff_false]
      have := ih.1
      omega

theorem paid_iff_bill : Paid near H m z ↔ Billed near H m z := by
  rw [Paid,checked_iff, and_comm, ← (bad z).2]
  change _ ↔ ∀ d, (m.map (requestFee near)).sum d + (z.map (rowFee H)).sum d ≤ (threshold d).toNat
  have unit (p : Unit → Prop) : (∀ a, p a) ↔ p () :=
    ⟨fun h => h (),fun h t => by cases t; exact h⟩
  simp only [Pay,display_sum,rows_sum,threshold,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,zero_add,Bool.toNat_false,Nat.cast_zero,unit]

theorem billed_iff (cap : m.card * 4 ≤ H) : Honest near m ↔ ∃! z, Billed near H m z := by
  simp_rw [← paid_iff_bill]
  exact paid_iff near cap

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
