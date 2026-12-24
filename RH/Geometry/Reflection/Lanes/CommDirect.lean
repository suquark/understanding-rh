import RH.Geometry.Reflection.Lanes.CommMatrix

/-! At a coordinate other than j, summing over the two possible bits
forces the monomial indices to agree. Their parity then fixes bit j. -/
namespace BinaryExplicit.Comm
variable {X : Type} [Fintype X] [DecidableEq X]

private lemma other (s t : Half X) (hne : s ≠ t) (j : X) :
    ∃ i, i ≠ j ∧ s.val i ≠ t.val i := by
  by_contra! h
  have he : ∑ i ∈ Finset.univ.erase j, v s.val i = ∑ i ∈ Finset.univ.erase j, v t.val i :=
    Finset.sum_congr rfl fun i hi => by rw [v,v,h i (Finset.mem_erase.mp hi).1]
  have eq : mass s.val = mass t.val := s.property.trans t.property.symm
  rw [mass,mass,← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (v t.val) (Finset.mem_univ j),he,add_right_inj] at eq
  apply hne
  refine Subtype.ext (funext fun i => ?_)
  by_cases hi : i = j
  · subst i
    cases a : s.val j <;> cases b : t.val j <;> simp_all [v]
  · exact h i hi

theorem even_turn (s t : Half X) (j : X) :
    ∑ x : H X, inc x s.val * inc t.val (turn j x) = if s = t then 1 else 0 := by
  let z := fun i b => keep b (s.val i) * keep (t.val i) (if i = j then !b else b)
  simp only [inc,← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum (κ:=fun _ : X => Bool) z).symm.trans ?_
  split
  · subst t
    apply Finset.prod_eq_one
    intro i _
    rw [Fintype.sum_bool]
    dsimp [z]
    split_ifs <;> cases s.val i <;> decide
  · rename_i ne
    obtain ⟨i,h,k⟩ := other s t ne j
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Fintype.sum_bool]
    cases a : s.val i <;> cases b : t.val i <;> simp [a,b,z,h,keep,CharTwo.add_self_eq_zero] at k ⊢

def pass (s t : H X) (j : X) (x : H X) : K :=
  inc (turn j x) s * inc t x + inc x s * inc t (turn j x)

/-- Both local terms together yield independent equality tests. -/
theorem single (s t : Half X) (j i : X) :
    ∑ x : H X, v x i * pass s.val t.val j x =
      (if s = t then 1 else 0) * (if j = i then 1 else 0) := by
  let a := fun x => v x i * (inc (turn j x) s.val * inc t.val x)
  have h : ∑ x, a (turn j x) = ∑ x, a x := Equiv.sum_comp ((twice j).toPerm) a
  simp only [pass,mul_add,Finset.sum_add_distrib]
  rw [← h,← Finset.sum_add_distrib]
  simp only [a,twice j _,← add_mul,moved,← Finset.mul_sum,even_turn]
  simp [eq_comm,mul_comm]

end BinaryExplicit.Comm
