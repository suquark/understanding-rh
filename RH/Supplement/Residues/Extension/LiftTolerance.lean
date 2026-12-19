module
public import RH.Supplement.Residues.Extension.LiftCases
public import RH.Supplement.Places.Correction.CashRange

/-! Reserve space for clipping one shared price per residue. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open Correction
variable {X : Type}

def cuts : Test X → List (Cut X)
  | .yes | .no => []
  | .atom f => [.mono f]
  | .both s t | .either s t => cuts s ++ cuts t

theorem stable {t : Test X} {x y : X → ℝ} (l : List (Cut X))
    (all : cuts t ⊆ l) {a : Amount} (pos : 0 < a.val)
    (holds : t.holds (room l a).val x)
    (near : ∀ i, |y i - x i| ≤ (room l a).val) : t.holds a.val y := by
  induction t with
  | yes => trivial
  | no => contradiction
  | atom f =>
    have h : Cut.mono f ∈ l := all List.mem_cons_self
    have m := (abs_le.mp (endpoint h pos (room_spec l pos).1.le le_rfl near)).2
    simp only [Cut.score,Cut.mono,mul_zero,sub_zero,Rat.cast_one,one_mul] at m
    change f.eval x ≤ (room l a).val at holds
    change f.eval y ≤ a.val
    linarith
  | both s t hs ht =>
    have ab : cuts s ⊆ l ∧ cuts t ⊆ l :=
      ⟨fun _ h => all (List.mem_append_left _ h),fun _ h => all (List.mem_append_right _ h)⟩
    exact ⟨hs ab.1 holds.1,ht ab.2 holds.2⟩
  | either s t hs ht =>
    have ab : cuts s ⊆ l ∧ cuts t ⊆ l :=
      ⟨fun _ h => all (List.mem_append_left _ h),fun _ h => all (List.mem_append_right _ h)⟩
    exact Or.imp (hs ab.1) (ht ab.2) holds

def tiny (t : Test X) (e : Amount) := room (cuts t) e

theorem tiny_pos (t : Test X) {e : Amount} (h : 0 < e.val) : 0 < (tiny t e).val :=
  (room_spec _ h).1

theorem local_control (t : Test X) {e : Amount} (he : 0 < e.val) {x y : X → ℝ}
    (holds : t.holds (tiny t e).val x)
    (near : ∀ i ∈ t.vars, |y i - x i| ≤ (tiny t e).val) :
    t.holds e.val y := by
  classical
  let v : X → ℝ := fun i => if i ∈ t.vars then y i else x i
  have close : ∀ i, |v i - x i| ≤ (tiny t e).val := by
    intro i
    by_cases h : i ∈ t.vars
    · simpa only [v,ite_eq_left h] using near i h
    simp only [v,ite_eq_right h,sub_self,abs_zero]
    exact (tiny_pos _ he).le
  have b := stable (t:=t) _ (List.Subset.refl _) he holds close
  exact (t.congr _ (fun i h => show v i = y i from ite_eq_left h)).mp b

end ExactPrice.Residue.Room
end
