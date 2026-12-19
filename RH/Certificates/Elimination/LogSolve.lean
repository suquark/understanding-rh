module
public import RH.Certificates.Elimination.LogLift
import Mathlib.Tactic.Linarith

/-! Projection and back substitution terminate by the length of the list.
Only the final constant inequalities need a comparison. -/
@[expose] public section
namespace ExactPrice
variable {X : Type*}

def Near (xs : List X) (rows : List (Cut X)) :=
  ∀ ε : ℝ, 0 < ε → ∃ x : X → ℝ, (∀ i ∉ xs, x i = 0) ∧ Fits rows ε x

theorem at_zero {rows : List (Cut X)} (good : Near [] rows) :
    check rows (fun _ => .zero) = true := by
  rw [check_iff]
  intro a ha
  have fixed (ε : ℝ) (pos : 0 < ε) : a.f.eval (read (fun _ => .zero)) ≤ (a.slack:ℝ)*ε := by
    obtain ⟨x,zero,ok⟩ := good ε pos
    have e : x = read (fun _ => .zero) := by
      funext i
      rw [zero i (by simp),read,Amount.val_zero]
    exact sub_nonpos.mp (e ▸ ok a ha : a.score (read (fun _ => .zero)) ε ≤ 0)
  rw [Cut.score,mul_zero,sub_zero]
  by_contra! bad
  let t := a.f.eval (read (fun _ => .zero))
  let c := |(a.slack:ℝ)| + 1
  have hc : 0 < c := by unfold c; positivity
  have pos := div_pos bad hc
  have lower : (a.slack:ℝ) * (t/c) < t := calc
    _ < c * (t/c) := mul_lt_mul_of_pos_right
      ((le_abs_self (a.slack:ℝ)).trans_lt (lt_add_one _)) pos
    _ = t := mul_div_cancel₀ _ hc.ne'
  exact lower.not_ge (fixed (t/c) pos)

variable [DecidableEq X]

lemma projected {i : X} {xs : List X} {rows : List (Cut X)} (fine : Near (i::xs) rows) :
    Near xs (project i rows) := by
  intro ε he
  obtain ⟨x,sub,sat⟩ := fine ε he
  refine ⟨Function.update x i 0,?_,drop i sat⟩
  intro j hj
  by_cases h : j = i
  · subst j; simp
  · rw [Function.update_of_ne h]
    exact sub j (by simp [hj,h])

/-- Materialize each recovered price once. A bare chain of function-valued
updates can recompute earlier endpoints whenever a row reads a coordinate. -/
structure Answer (X : Type*) where
  get : X → Amount

@[noinline] def save (i : X) (u : Answer X) (a : Amount) : Answer X :=
  ⟨Function.update u.get i a⟩

def back (i : X) (rows : List (Cut X)) (u : Answer X) : Answer X :=
  save i u (Amount.middle ((low i rows).map (number u.get)) ((high i rows).map (number u.get)))

def solve : List X → List (Cut X) → Option (Answer X)
  | [], rows => if check rows (fun _ => .zero) then some ⟨fun _ => .zero⟩ else none
  | i::xs, rows => (solve xs (project i rows)).map (back i rows)

theorem sound {xs : List X} {rows : List (Cut X)} {u : Answer X}
    (sol : solve xs rows = some u) : Fits rows 0 (read u.get) := by
  induction xs generalizing rows u with
  | nil =>
    rw [solve] at sol
    split at sol
    · cases sol
      exact (check_iff ..).mp ‹_›
    · contradiction
  | cons i xs ih =>
    rw [solve,Option.map_eq_some_iff] at sol
    obtain ⟨v,h,rfl⟩ := sol
    exact restore_ok i rows v.get (ih h)

theorem complete {xs : List X} {rows : List (Cut X)} (fine : Near xs rows) :
    ∃ u, solve xs rows = some u := by
  induction xs generalizing rows with
  | nil => simp [solve,at_zero fine]
  | cons i xs ih =>
    obtain ⟨u,h⟩ := ih (projected fine)
    exact ⟨_,by rw [solve,h]; rfl⟩

end ExactPrice
