import RH.Digits.Comparison.WeightTablePaidRows

/-! Growing the history keeps every earlier split. The new row and
the earlier rows exhaust the records of the enlarged table. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Weight.Table
open BinaryInitial
open BinaryCompute (Params Slot Start degree)

variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K]
  {p : Ω → Obj K Plane → ℝ} {J : Ice G (ZMod 2)}
  (v : Params) (sign : Bool) (k : Slot v)

/-- Removing the last choice preserves all previous inputs and pieces.
The newest input also depends only on that shorter history. -/
theorem all_rows (j : ℕ) (hj : j < degree v) :
    stages v sign k (j+1) =
      (BinaryInitial.chain (stages v sign k j) (oneRow v sign k j)).comap
        (fun i => (i.1,splitHistory v j i.2)) := by
  let g := geo v sign k
  have prev (n : ℕ) (hn : n < j) :
      divideRow g (stageInput v (j+1)) n =
        (divideRow g (stageInput v j) n).comap (old v j) := by
    have eq : (fun i => (stageInput v (j+1) i).pick n) =
        (fun i => (stageInput v j (old v j i)).pick n) := funext fun i => pick_next v j i hn
    rw [divideRow, eq, input_next v j hn.le hj]
    rfl
  have last : divideRow g (stageInput v (j+1)) j =
      (oneRow v sign k j).comap (fun i => (old v j i,i.2 (Fin.last j))) := by
    have eq : (fun i => (stageInput v (j+1) i).pick j) =
        (fun i : State v (j+1) => (i.2 (Fin.last j)).val) :=
      funext fun i => pick_eq v (j+1) i (Nat.lt_succ_self j)
    rw [divideRow,eq,input_next v j le_rfl hj]
    rfl
  apply View.ext
  intro s i i'
  constructor
  · rintro ⟨first,hold⟩
    refine ⟨⟨first,?_⟩,?_⟩
    · intro n
      have h : (divideRow g (stageInput v (j+1)) n).rel s i i' := hold n.castSucc
      rw [prev n n.isLt] at h
      exact h
    · have h : (divideRow g (stageInput v (j+1)) j).rel s i i' := hold (Fin.last j)
      rw [last] at h
      exact h
  · rintro ⟨⟨first,hold⟩,new⟩
    refine ⟨first,?_⟩
    rintro ⟨n,hn⟩
    change (divideRow g (stageInput v (j+1)) n).rel s i i'
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl|lt
    · rw [last]
      exact new
    rw [prev n lt]
    exact hold ⟨n,lt⟩

theorem steps (rows : Direct.Table (G.map p)) (j : ℕ) (hj : j ≤ degree v) :
    Extends p J (starts v sign k) (stages v sign k j)
      ((j:ℝ) * unitCost v) := by
  induction j with
  | zero =>
    intro U _ _ m π V W b z f e hv paid
    let _ : Nonempty (History v 0) := ⟨zeros v 0⟩
    let g : (U × History v 0) ≃ U := ⟨Prod.fst,fun i => (i,zeros v 0),
      fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i),fun _ => rfl⟩
    have eq (Y : View Plane U) (h : (starts v sign k).comap π ≤ Y) :
        Y.comap Prod.fst ⊔ (stages v sign k 0).comap
          (fun i : U × History v 0 => (π i.1,i.2)) = Y.comap g := by
      apply View.ext
      exact fun _ _ _ => ⟨And.left,fun hx => ⟨hx,h hx,fun i => Fin.elim0 i⟩⟩
    rw [eq V hv,Nat.cast_zero,zero_mul,add_zero]
    have more : W.comap g ≤ W.comap Prod.fst ⊔ (stages v sign k 0).comap
        (fun i : U × History v 0 => (π i.1,i.2)) := le_sup_left
    intro ε he
    filter_upwards [(paid.reindex rows g) ε he,
      J.center_mono (sup_le_sup more (le_refl (View.copy Reflection.Mirror.tip (b ∘ g))))]
      with u hp hm
    exact hp.trans (add_le_add (add_le_add hm le_rfl) le_rfl)
  | succ j ih =>
    let _ : Nonempty (History v j) := ⟨zeros v j⟩
    let _ : Nonempty (Choice v j) := ⟨⟨0,range_pos v j⟩⟩
    let _ : Nonempty (History v (j+1)) := ⟨zeros v (j+1)⟩
    rw [all_rows v sign k j hj,Nat.cast_succ,add_mul,one_mul]
    intro U _ _ m π V W b z f e hv paid
    have next := Extends.chain (D:=History v j) (E:=Choice v j)
      (ih (Nat.le_of_succ_le hj)) rows (one v sign k rows j hj) π hv paid
    exact next.reindex rows (Equiv.prodCongr (Equiv.refl U) (splitHistory v j))

end UniformDigits.Weight.Table
