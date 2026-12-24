import Supplement.Sector.TicketLower

/- Replacing the leg names preserves the complete list at each search depth,
   including its order and the outcomes of the odd-entry filter. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget ExactPrice TicketLower

namespace TicketInput

variable {I J : Type} [DecidableEq I] [DecidableEq J]

private lemma update_comp (e : I ≃ J) (f : J → ℕ) (i : I) (z : ℕ) :
    (fun j => Function.update f (e i) z (e j)) = Function.update (fun j => f (e j)) i z := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem vectors_equiv (e : I ≃ J) (m : ℕ) (ps : List I) :
    (vectors m (ps.map e)).map (fun a => a ∘ e) = vectors m ps := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    rw [List.map_cons, vectors, vectors, List.map_flatMap, ← ih]
    simp only [List.map_map]
    refine congrArg (fun g : ℕ → List (I → ℕ) => (List.range (m+1)).flatMap g) ?_
    funext v
    refine congrArg (fun g : (J → ℕ) → I → ℕ => (vectors m (ps.map e)).map g) ?_
    exact funext fun x => update_comp e x i v

theorem scan_equiv {K : Type} [DecidableEq K] (e : I ≃ J) (d : I ≃ K) (ps rs : List I)
    (emit : ℕ → (I → ℕ) → (I → ℕ) → Option (RawCode × Amount)) :
    scan (ps.map e) (rs.map d) (fun N a r => emit N (a ∘ e) (r ∘ d)) =
      scan ps rs emit := by
  funext m
  unfold scan
  rw [← vectors_equiv e m ps, ← vectors_equiv d m rs]
  simp only [List.flatMap_map, List.filterMap_map, Function.comp_def]

end TicketInput
