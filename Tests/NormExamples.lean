import RH.Prices.Height.Powers

open OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

/-! A binary column can copy a single input twice. The estimate is per
output entry, and the factor for the number of entries cannot be deleted. -/
example :
    (∑ y : Bool, |act (fun _ : Unit × Bool => (1 : ℤ)) (fun _ => (1 : ℚ)) y|) = 2 ∧
    (∑ _ : Unit, |(1:ℚ)|) = 1 := by
  norm_num [act, Fintype.sum_bool]

/-! One output selects 3, the other selects 3 and -4. The input has
absolute sum 7, while the two resulting coordinates are 3 and -1. -/
example :
    let v : Fin 3 → ℚ := fun i => if i.val = 0 then 3 else if i.val = 1 then -4 else 0
    let d : Fin 3 × Bool → ℤ := fun p => if p.1.val = 0 ∨ (p.1.val = 1 ∧ p.2 = true) then 1 else 0
    (∑ i, |v i|) = 7 ∧ act d v false = 3 ∧ act d v true = -1 := by
  norm_num [act, Fin.sum_univ_succ]

/-! Zero source entries, including an empty array, contribute zero. -/
example (y : Bool) (d : Empty × Bool → ℤ) (v : Empty → ℚ) : act d v y = 0 := by
  simp [act]
