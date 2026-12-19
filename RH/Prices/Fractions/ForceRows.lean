module
public import RH.Prices.Fractions.RealFractions

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable {A : Rows K I}
lemma Rows.down (A : Rows K I) {B : Rows K I} (sub : B.rows ≤ A.rows)
    {P : Distance I → Prop} (v : A.sees P) : B.sees P :=
  v.filter_mono sub

/-- If the desired inequality failed with a fixed margin, we could
request its reverse with that margin before inserting new positions. -/
theorem Rows.force (A : Rows K I) (i : I → J) (a b : Distance I → ℝ)
    (argument : ∀ B : Rows K I, B.rows ≤ A.rows →
       ∃ C : Rows K J, Keeps B i C ∧ C.sees (fun d => a (d.pull i) ≤ b (d.pull i)))
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    ∀ ε : ℝ, 0 < ε → A.sees (fun d => a d ≤ b d + ε) := by
  intro ε he
  by_contra n
  have seen : ∃ᶠ p in A.rows, b (distTable p) + ε ≤ a (distTable p) := by
    intro h
    exact n (h.mono fun _ t => (not_le.mp t).le)
  obtain ⟨C,k,last⟩ := argument (A.refine (P:=fun d => b d + ε ≤ a d) seen) inf_le_left
  have rev : (A.refine (P:=fun d => b d + ε ≤ a d) seen).sees (fun d => b d + ε ≤ a d) :=
    Rows.here (P:=fun d => b d + ε ≤ a d) seen
  obtain ⟨_,lo,hi⟩ := ((k _ _ (hb.add (.const ε)) ha rev).and last).exists
  linarith only [lo,hi,he]

theorem Sharp.force (s : Sharp A) (i : I → J) (a b : Distance I → ℝ)
    (argument : ∀ B : Rows K I, B.rows ≤ A.rows →
       ∃ C : Rows K J, Keeps B i C ∧ C.sees (fun d => a (d.pull i) ≤ b (d.pull i)))
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    A.sees (fun d => a d ≤ b d) :=
  s a b ha hb (A.force i a b argument ha hb)

lemma Sharp.le (s : Sharp A) (a b : Distance I → ℝ)
    (approach : ∀ ε : ℝ, 0 < ε → A.sees (fun d => a d ≤ b d + ε))
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    A.sees (fun d => a d ≤ b d) := s a b ha hb approach

variable [Fintype I] [Fintype J] [Nonempty I]
/-- The two endpoints and the proportion can be specified separately
for every member of the finite list. -/
theorem Rows.insertList (A : Rows K I) (a b : J → I) (t : J → ℝ)
    (ht : ∀ j, t j ∈ Set.Icc 0 1) :
    ∃ B : Rows K (I ⊕ J), Sharp B ∧ Keeps A Sum.inl B ∧
      B.sees (fun d => ∀ j, Between d (.inl (a j)) (.inl (b j)) (.inr j) (t j)) := by
  suffices claim : ∀ s : Finset J, ∃ B : Rows K (I ⊕ J), Sharp B ∧ Keeps A Sum.inl B ∧
      B.sees (fun d => ∀ j ∈ s, Between d (.inl (a j)) (.inl (b j)) (.inr j) (t j)) by
    simpa [Rows.sees] using claim Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨B,e,k,_⟩ := A.add a b (t:=0) (by simp)
    exact ⟨B,e,k,Eventually.of_forall fun _ j hj => (Finset.notMem_empty j hj).elim⟩
  | @insert j s hj ih =>
    obtain ⟨B,_,ab,v⟩ := ih
    let i : I ⊕ J → Option (I ⊕ J) := some
    obtain ⟨C,_,bc,w⟩ := B.mix i (·.getD (.inl (a j))) (·.getD (.inl (b j)))
      (fun _ => rfl) (fun _ => rfl) (ht j)
    let f : I ⊕ J → Option (I ⊕ J) := Sum.elim (some ∘ Sum.inl)
      (fun l => if l=j then none else some (.inr l))
    let E := C.read f 1 zero_le_one
    have ae : Keeps A Sum.inl E := by
      intro l r hl hr le
      apply Rows.read_iff.mpr
      simp only [one_mul]
      exact (ab.trans bc) _ _ hl hr le
    have seg (l : J) (hl : l ∈ insert j s) :
        E.sees (fun d => Between d (.inl (a l)) (.inl (b l)) (.inr l) (t l)) := by
      apply Rows.read_iff.mpr
      rcases Finset.mem_insert.mp hl with e|e
      · subst l
        simpa [Between,f] using
          (show C.sees (fun d => Between d (some (.inl (a j))) (some (.inl (b j))) none (t j))
            from w.mono fun _ x => x.1 none)
      have ne : l ≠ j := fun p => hj (p ▸ e)
      have old := bc.between (a:=.inl (a l)) (b:=.inl (b l)) (c:=.inr l)
        (t:=t l) (v.mono fun _ z => z l e)
      simpa [Between,f,ne,i] using old
    obtain ⟨D,sharpD,ed,_⟩ := E.corrected
    exact ⟨D,sharpD,ae.trans ed,(eventually_all_finset _).mpr fun l h => ed.between (seg l h)⟩

end InsertRows
