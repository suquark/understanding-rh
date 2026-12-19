module
public import RH.Bounds.Pullback.PullValue

/-! To pay for a copied observation, only distinct outputs matter.
Two sites, the origin and the observation site, receive the same
label. Pulling this diagonal back to all original inputs needs one
restriction. The label count is read directly from the input list. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

namespace Single
variable (s : Grid) (k : ℕ)

def endpoints : Fin 2 → Grid := ![0,s]

def line : Array (Fin k) :=
  ⟨RawLabel.label (endpoints s) k,fun j => finFunctionFinEquiv (fun _ => j)⟩

theorem line_match (i : Fin 2) (x y : Fin k)
    (h : (line s k).like (endpoints s i) x y) : x = y := by
  have eq := h i rfl
  apply Fin.ext
  simpa [line,RawLabel.label,RawLabel.assignment] using eq

theorem exact_line : (line s k).Exact where
  origin h := line_match s k 0 _ _ h
  active _ := by simp [line,RawLabel.label,RawLabel.assignment]
  support i nz := by
    change (if ∀ a b, RawLabel.assignment i a = RawLabel.assignment i b then
      (1:ℚ) else 0) ≠ 0 at nz
    split at nz
    next ok =>
      refine ⟨RawLabel.assignment i 0,?_⟩
      exact (Equiv.eq_symm_apply finFunctionFinEquiv).mp (funext fun j => ok _ j)
    next => exact (nz rfl).elim

variable {X A B : Type} [DecidableEq A] (a : Labels X) (u : X → A)
def letters := (a.all.map u).dedup
def index (x : X) := Column.index (letters a u) (u x)
    (List.mem_dedup.mpr (List.mem_map_of_mem (a.cover x)))

theorem index_eq (x y : X) : index a u x = index a u y ↔ u x = u y := by
  have same (x : X) : (letters a u).get (index a u x) = u x := Column.at_index ..
  refine ⟨fun h => (same x).symm.trans ((congrArg _ h).trans (same y)),fun h => ?_⟩
  exact Fin.ext (congrArg (letters a u).idxOf h)

def sample (i : Fin (letters a u).length) : X :=
  let v := (letters a u).get i
  let hv : v ∈ a.all.map u := List.mem_dedup.mp (List.get_mem _ i)
  a.all.get ⟨(Column.index _ v hv).val, by simpa using (Column.index _ v hv).isLt⟩

theorem sample_ok (i : Fin (letters a u).length) : index a u (sample a u i) = i := by
  have h : (letters a u).get i ∈ a.all.map u := List.mem_dedup.mp (List.get_mem _ i)
  have q := Column.at_index (a.all.map u) _ h
  apply List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  refine (Column.at_index ..).trans ?_
  rw [List.get_eq_getElem,List.getElem_map] at q
  exact q

theorem count [Finite B] (c : X → B) (h : ∀ x y, u x = u y ↔ c x = c y) :
    (letters a u).length ≤ Nat.card B := by
  let f := sample a u
  have inj : Function.Injective (c ∘ f) := by
    intro i j e
    have t := ((index_eq a u _ _).mpr ((h (f i) (f j)).mpr e))
    exact (sample_ok a u i).symm.trans (t.trans (sample_ok a u j))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ inj

def view : Data X := ⟨a,[Column.output a s u]⟩

theorem copy : (line s (letters a u).length).Copies (table (view s a u)) (index a u) := by
  intro p hp x y e
  rw [table_like,off_zero _ hp]
  intro c hc h
  obtain rfl := List.mem_singleton.mp hc
  change s = p at h
  subst p
  exact (Column.output_eq ..).mpr
    ((index_eq a u x y).mp (line_match _ _ 1 _ _ e))

end Single

end ExactPrice.Pullback
end
