module
public import RH.Supplement.Certificates.Elimination.QuoteElim

/-! A closed test solely on the ground entries. If each branch has
a nonnegative projected left side, no strictly feasible branch exists.
If one branch has all projected left sides negative, it extends. -/
@[expose] public section
namespace ExactPrice.Elimination

variable {A : Type*} {B : Type*} [DecidableEq A] [DecidableEq B]

def base : Lin (A ⊕ B) → Lin A
  | .var (.inl a) => .var a
  | .var (.inr _) => .zero
  | .const c => .const c
  | .plus f g => .plus (base f) (base g)
  | .mul q f => .mul q (base f)

omit [DecidableEq A] [DecidableEq B] in
theorem base_eval (f : Lin (A ⊕ B)) (x : A → ℝ) :
    (base f).eval x = f.eval (Sum.elim x (fun _ => 0)) := by
  induction f with
  | var i => cases i <;> simp [base,Lin.eval]
  | const _ => rfl
  | plus _ _ h k => rw [base,Lin.eval,Lin.eval,h,k]
  | mul _ _ h => rw [base,Lin.eval,Lin.eval,h]

def right (rows : List (Lin (A ⊕ B))) : List B :=
  ((rows.flatMap Lin.vars).filterMap Sum.getRight?).dedup

def leftover (rows : List (Lin (A ⊕ B))) :=
  forget (right rows) (rows.map Cut.mono)

def blocked (rows : List (Lin (A ⊕ B))) : Test A :=
  .any (fun c => .atom (base c.f).neg) (leftover rows)

def obstruction (t : Test (A ⊕ B)) : Test A :=
  Test.all blocked t.casesOf

theorem blocked_iff (l : List (Lin (A ⊕ B))) (x : A → ℝ) :
    (blocked l).holds 0 x ↔
      ∃ c ∈ leftover l, 0 ≤ c.f.eval (Sum.elim x (fun _ => 0)) := by
  simp only [blocked,Test.any_ok,Test.holds,Lin.eval_neg,base_eval,neg_nonpos]

theorem project_rows (l : List (Lin (A ⊕ B))) (x : A → ℝ) (y : B → ℝ)
    {δ : ℝ} (p : Test.pass l δ (Sum.elim x y)) :
    Fits (leftover l) δ (Sum.elim x (fun _ => 0)) := by
  let v := fun i => if i ∈ right l then y i else 0
  refine lower (right l) x v (fun _ h => ite_eq_right h) ?_
  intro c hc
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hc
  have eq : f.eval (Sum.elim x v) = f.eval (Sum.elim x y) := by
    apply Lin.congr
    rintro (a|b) h
    · rfl
    have hb : b ∈ right l := List.mem_dedup.mpr <| List.mem_filterMap.mpr
      ⟨Sum.inr b,List.mem_flatMap.mpr ⟨f,hf,h⟩,rfl⟩
    exact ite_eq_left hb
  simpa only [Cut.score,Cut.mono,eq,Rat.cast_one,one_mul,sub_nonpos] using p f hf

theorem strict {t : Test (A ⊕ B)} {δ : ℝ} (small : δ < 0)
    {x : A → ℝ} {y : B → ℝ} (sat : t.holds δ (Sum.elim x y)) :
    ¬ (obstruction t).holds 0 x := by
  obtain ⟨l,hl,p⟩ := (t.unroll ..).mp sat
  have good : positive (leftover l) := kept _ (by
    intro c hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    exact one_pos)
  intro no
  obtain ⟨c,hc,nonneg⟩ := (blocked_iff l x).mp ((Test.all_ok ..).mp no l hl)
  have h := project_rows l x y p c hc
  have neg := mul_neg_of_pos_of_neg (Rat.cast_pos.mpr (good c hc) : (0:ℝ) < c.slack) small
  exact nonneg.not_gt ((sub_nonpos.mp h).trans_lt neg)

theorem extends_row {t : Test (A ⊕ B)} {x : A → Amount}
    (h : ¬ (obstruction t).holds 0 (read x)) :
    ∃ y : B → Amount, t.holds 0 (Sum.elim (read x) (read y)) := by
  rw [obstruction,Test.all_ok] at h
  push Not at h
  obtain ⟨l,hl,ok⟩ := h
  rw [blocked_iff] at ok
  have good : Fits (leftover l) 0 (Sum.elim (read x) (fun _ => 0)) := by
    intro c hc
    rw [Cut.score,mul_zero,sub_zero]
    exact le_of_not_ge fun a => ok ⟨c,hc,a⟩
  obtain ⟨y,hy⟩ := lift (right l) (rows:=l.map Cut.mono) x good
  refine ⟨y,(t.unroll ..).mpr ⟨l,hl,fun f hf => ?_⟩⟩
  simpa only [Cut.score,Cut.mono,mul_zero,sub_zero] using hy _ (List.mem_map_of_mem hf)

end ExactPrice.Elimination
end
