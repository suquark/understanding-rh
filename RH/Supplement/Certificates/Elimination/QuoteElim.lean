module
public import RH.Certificates.Logarithms.LogLaws
import Mathlib.Tactic.Linarith

/-! Projection keeps the strict slack needed to detect failure with
closed inequalities. A lower endpoint increases with a tightened
tolerance and an upper endpoint decreases. Their difference has a
strictly positive slack coefficient, even when the slopes cancel. -/
@[expose] public section
namespace ExactPrice.Elimination

variable {A : Type*} {B : Type*} [DecidableEq A] [DecidableEq B]

def forget : List B → List (Cut (A ⊕ B)) → List (Cut (A ⊕ B))
  | [], rows => rows
  | i::s, rows => forget s (project (.inr i) rows)

variable {X : Type*} [DecidableEq X]
def positive (rows : List (Cut X)) := ∀ a ∈ rows, 0 < a.slack

theorem through {rows : List (Cut X)} (pos : positive rows) (i : X) :
    positive (project i rows) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact pos z (List.mem_filter.mp h).1
  obtain ⟨l,hl,m⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
  have lo := of_decide_eq_true (List.mem_filter.mp ha).2
  have hi := of_decide_eq_true (List.mem_filter.mp hb).2
  have pl := pos a (List.mem_filter.mp ha).1
  have ph := pos b (List.mem_filter.mp hb).1
  change 0 < -(a.f.slope i)⁻¹ * a.slack - -(b.f.slope i)⁻¹ * b.slack
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hi)) ph).trans
    (mul_pos (neg_pos.mpr (inv_lt_zero.mpr lo)) pl))

theorem kept (s : List B) {rows : List (Cut (A ⊕ B))} (pos : positive rows) :
    positive (forget s rows) := by
  induction s generalizing rows with
  | nil => exact pos
  | cons b s ih => exact ih (through pos (.inr b))

theorem lower (s : List B) {rows : List (Cut (A ⊕ B))} {δ : ℝ} (x : A → ℝ)
    (y : B → ℝ) (support : ∀ i ∉ s, y i = 0)
    (ok : Fits rows δ (Sum.elim x y)) :
    Fits (forget s rows) δ (Sum.elim x (fun _ => 0)) := by
  induction s generalizing rows y with
  | nil =>
    have e : y = fun _ => 0 := funext fun b => support _ (by simp)
    rwa [e] at ok
  | cons b s ih =>
    rw [forget]
    apply ih (Function.update y b 0)
    · intro i hi
      by_cases e : i = b
      · simp [e]
      rw [Function.update_of_ne e]
      exact support i (by simp [e,hi])
    · have eq : Sum.elim x (Function.update y b 0) =
          Function.update (Sum.elim x y) (Sum.inr b) 0 := by
        funext j
        rcases j with a|i
        · simp
        · by_cases e : i = b <;> simp [e]
      rw [eq]
      exact drop _ ok

theorem lift (s : List B) {rows : List (Cut (A ⊕ B))} (x : A → Amount)
    (ok : Fits (forget s rows) 0 (Sum.elim (read x) (fun _ => 0))) :
    ∃ y : B → Amount, Fits rows 0 (Sum.elim (read x) (read y)) := by
  induction s generalizing rows with
  | nil =>
    refine ⟨fun _ => .zero,?_⟩
    have e : read (fun _ : B => .zero) = fun _ => 0 := funext (fun _ => Amount.val_zero)
    rw [e]
    exact ok
  | cons b s ih =>
    obtain ⟨y,hy⟩ := ih (rows:=project (.inr b) rows) ok
    let u := Sum.elim x y
    have e : read u = Sum.elim (read x) (read y) := by
      funext i
      cases i <;> rfl
    have valid := restore_ok (.inr b) rows u (by rwa [e])
    let v := restore (.inr b) rows u
    refine ⟨v ∘ Sum.inr,?_⟩
    have agree : Sum.elim (read x) (read (v ∘ Sum.inr)) = read v := by
      funext i
      cases i with
      | inl a =>
        change (x a).val = (restore (.inr b) rows u (.inl a)).val
        rw [restore,Function.update_of_ne (by simp)]
        rfl
      | inr i => rfl
    rw [agree]
    exact valid

end ExactPrice.Elimination
end
