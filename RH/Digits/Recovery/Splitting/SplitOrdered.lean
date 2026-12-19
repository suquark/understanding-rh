module
public import RH.Digits.Recovery.Splitting.SplitPass

/-! A row processes the first coordinate, then the second on the
extended table. A list processes rows in order, skipping duplicates. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad.Pass
open DigitLabels Birth
variable {A B X ι : Type} {S : State}

def both (p : Pass A B) : Pass (A × A) (B × B) :=
  follow (read p Prod.fst) p (fun a _ => a.2) Prod.mk

def double (enc : X → B) (x : X × X) := (enc x.1,enc x.2)

theorem both_ok (p : Pass A B) (a : S.E → A × A) (enc : X → B) {ε : ℝ}
    (P Q : (T : State) → Hom S T → (T.E → X) → Prop)
    (l : Exec p (Prod.fst ∘ a) enc ε P)
    (r : ∀ T (f : Hom S T), Exec p (Prod.snd ∘ a ∘ f) enc ε (fun U g => Q U (f.trans g))) :
    Exec (both p) a (double enc) (ε + ε) (fun T f z =>
      P T f (Prod.fst ∘ z) ∧ Q T f (Prod.snd ∘ z)) := by
  refine (l.read Prod.fst (c:=a) (fun _ => rfl)).follow (q:=p) (mid:=enc) (fun a _ => a.2)
    Prod.mk Prod.mk (fun _ _ => rfl) le_rfl ?_
  intro T f x hx
  exact (r T f).weaken (fun U g y h => ⟨hx U g,h⟩)

def entries (enc : X → B) (a : ι → X) := enc ∘ a

def rows [Zero B] [DecidableEq ι] (p : ι → Pass A B) :
    List ι → Pass (ι → A) (ι → B)
  | [] => single (fun _ => 0)
  | i :: s =>
    if i ∈ s then rows p s else
      follow (rows p s) (p i) (fun a _ => a i) (fun z x => Function.update z i x)

def ordered [Zero B] (d : Labels ι) (p : ι → Pass A B) : Pass (ι → A) (ι → B) :=
  letI := d.eq
  rows p d.all.reverse

theorem ordered_ok [Fintype ι] [Zero X] [Zero B] (d : Labels ι)
    (p : ι → Pass A B) (a : S.E → ι → A) (enc : X → B) (e0 : enc 0 = 0)
    (ε : ι → ℝ) (P : ι → (T : State) → Hom S T → (T.E → X) → Prop)
    (each : ∀ i T (f : Hom S T), Exec (p i) (fun e => a (f e) i) enc (ε i)
      (fun U g => P i U (f.trans g))) :
    Exec (ordered d p) a (entries enc) (∑ i, ε i)
      (fun T f x => ∀ i, P i T f (fun e => x e i)) := by
  let := d.eq
  have fill (l : List ι) : Exec (rows p l) a (entries enc) (∑ i ∈ l.toFinset, ε i)
      (fun T f x => ∀ i ∈ l, P i T f (fun e => x e i)) := by
    induction l with
    | nil =>
      unfold rows
      refine single_ok (fun _ => 0) (fun _ => 0) ?_ (by simp) (by simp)
      intro e
      funext j
      exact e0.symm
    | cons i l ih =>
      unfold rows
      rw [List.toFinset_cons]
      by_cases hi : i ∈ l
      · simp only [ite_eq_left hi]
        rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hi)]
        refine ih.weaken fun _ _ _ h j hj => h j ?_
        rcases List.mem_cons.mp hj with hji|hj
        · exact hji.symm ▸ hi
        · exact hj
      simp only [ite_eq_right hi]
      rw [Finset.sum_insert (by simpa using hi),add_comm]
      refine ih.follow (q:=p i) (mid:=enc) (δ:=ε i) (fun a _ => a i)
        (fun z x => Function.update z i x) (fun z x => Function.update z i x)
        ?_ le_rfl ?_
      · intro z x
        funext j
        by_cases h : j = i
        · subst j
          simp [entries]
        · simp [entries,Function.update_of_ne h]
      intro T f x hx
      refine (each i T f).weaken ?_
      intro U g y hy j hj
      rcases List.mem_cons.mp hj with hji | hjs
      · subst j
        simp only [Function.update_self]
        exact hy
      · have hji : j ≠ i := fun e => hi (e ▸ hjs)
        simp only [Function.update_of_ne hji]
        exact hx U g j hjs
  have h := fill d.all.reverse
  have all : d.all.reverse.toFinset = Finset.univ := by
    ext i
    simp [d.cover i]
  rw [all] at h
  exact h.weaken fun _ _ _ u i => u i (List.mem_reverse.mpr (d.cover i))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad.Pass
end
