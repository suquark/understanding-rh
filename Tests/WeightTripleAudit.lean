import Supplement.Sector.Enumeration
import RH.Digits.Rows.WeightProgram

/-! At a fixed starting bit pair and mask, separate the row prefix from
the four freely chosen labels. This check compares labels before taking
outputs, so coincidences of the output integers do not merge choices. -/
namespace UniformDigits.Weight.Table.Audit
open BinaryCompute (Params Start degree)
open OneCompute (picks)

variable (v : Params)

/-- The four labels are uβ, bβ, uα, bα. -/
abbrev Labels (j : ℕ) :=
  Fin (2*Budget.T v j*Budget.F v) × Fin (2*Pair.T v 0*Pair.L v 0) ×
  Fin (2*Pair.T v 1*Pair.L v 1) × Fin (2*Pair.T v 0*Pair.L v 0)

theorem bound_e : 2*Pair.T v 1*Pair.L v 1 =
    2*Budget.T v (degree v)*Budget.F v := rfl

theorem bound_f : 2*Pair.T v 0*Pair.L v 0 = 2*Pair.L v 0 := by
  change 2*1*Pair.L v 0 = _
  rw [mul_one]

theorem indices (s : Start v) :
    ∃ e : Pair.D v ≃ History v (degree v - 1) × Labels v (degree v),
      ∀ i : Pair.D v,
        (∀ k < degree v - 1,
          (Pair.input v (s,i)).pick k =
            (stageInput v (degree v - 1) (s,(e i).1)).pick k) ∧
        (Program.firstEnd v (Pair.input v (s,i)), (picks (Pair.fan v (s,i)) 0).root,
          ((picks (Pair.fan v (s,i)) 1).left : ℤ), ((picks (Pair.fan v (s,i)) 0).left : ℤ)) =
          (((e i).2.1.val : ℤ), (e i).2.2.1.val,
            ((e i).2.2.2.1.val : ℤ), ((e i).2.2.2.2.val : ℤ)) := by
  change ∃ e : (History v (degree v) × Pair.Finals v) ≃
      History v (degree v - 1) × Labels v (degree v), ∀ i,
      (∀ k < degree v - 1,
        (stageInput v (degree v) (s,i.1)).pick k =
          (stageInput v (degree v - 1) (s,(e i).1)).pick k) ∧
      (((stageInput v (degree v) (s,i.1)).pick (degree v - 1) : ℤ),
        i.2.1.1.val, (i.2.2.val : ℤ), (i.2.1.2.val : ℤ)) =
        (((e i).2.1.val : ℤ), (e i).2.2.1.val, ((e i).2.2.2.1.val : ℤ),
          ((e i).2.2.2.2.val : ℤ))
  have hr : 0 < degree v := v.m_pos.trans_le v.row_bounds.1
  generalize hk : degree v = j at hr ⊢
  cases j with
  | zero => contradiction
  | succ k =>
    let e : History v (k+1) × Pair.Finals v ≃ History v k × Labels v (k+1) :=
      (Equiv.prodCongr (splitHistory v k) (Equiv.refl _)).trans
        { toFun := fun i => (i.1.1, i.1.2, i.2.1.1, i.2.2, i.2.1.2)
          invFun := fun t => ((t.1,t.2.1), (t.2.2.1,t.2.2.2.2), t.2.2.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    refine ⟨e, fun i => ⟨?_, ?_⟩⟩
    · exact fun _ hj => pick_next v k (s,i.1) hj
    exact congrArg (fun u : ℕ => ((u : ℤ),i.2.1.1.val,(i.2.2.val : ℤ),(i.2.1.2.val : ℤ)))
      (pick_eq v (k+1) (s,i.1) (Nat.lt_succ_self k))

theorem pieces (i : Pair.All v) :
    let p := Program.leaf v (Pair.input v i) (Pair.fan v i) 0
    (p 0,p 1,p 2) = ((i.2.2.1.2.val:ℤ) - i.2.2.1.1.val,
      Program.value v (Pair.input v i) 0 - i.2.2.1.2.val,
      (i.2.2.1.1.val:ℤ)) := rfl

#print axioms bound_e
#print axioms bound_f
#print axioms indices
#print axioms pieces
#print axioms Whole.End.listing_ok

end UniformDigits.Weight.Table.Audit
