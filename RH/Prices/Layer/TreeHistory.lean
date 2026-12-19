module
public import RH.Prices.Layer.TreeMid

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

variable [Fintype I] {d : ℕ} {V : Type} [Fintype V]

def Replays (B : Rows K J) (a : I → J) (W : Obj K V)
    (f g : Slot ι d → J) (ss : List (ι → ℕ)) :=
  ∀ {X : Type} [Fintype X] (Q : Rows K X) (k : J → X),
    Settled Q.rows id → Preserves B.rows k Q.rows →
    ∀ᶠ p in Q.rows, ∀ h : IsPseudo (distTable p),
      letI := h.space
      History (MidCost p (k ∘ a) W)
        (fun x => k (f (slot d x))) ss (fun x => k (g (slot d x)))

theorem replay (A : Rows K I) (W : Obj K V) (f : Slot ι d → I) (ss : List (ι → ℕ)) :
    ∃ (J : Type) (_ : Fintype J) (B : Rows K J) (k : I → J) (g : Slot ι d → J),
      Preserves A.rows k B.rows ∧ Replays B k W (k ∘ f) g ss := by
  induction ss with
  | nil =>
    obtain ⟨B,_,old,_⟩ := extend A id id id (fun _ => rfl) (fun _ => rfl) 0 ⟨le_rfl,zero_le_one⟩
    refine ⟨I,inferInstance,B,id,f,old,?_⟩
    intro X _ Q u _ _
    exact Eventually.of_forall fun p h => by let := h.space; rw [History]; rfl
  | cons s ss ih =>
    obtain ⟨J,_,B,k,g,old,path⟩ := ih
    obtain ⟨C,_,sub,up,pts⟩ := add B g (g ∘ shiftSlot s) (1/2) (by norm_num)
    refine ⟨J ⊕ Slot ι d,inferInstance,C,Sum.inl ∘ k,Sum.inr,compose old sub,?_⟩
    intro X _ Q u cl saved
    have mid (j : Slot ι d) : Q.sees (fun z =>
        Between z (u (.inl (g j))) (u (.inl (g (shiftSlot s j)))) (u (.inr j)) (1/2)) := by
      apply (preserves_dist saved).between
      filter_upwards [pts] with p h
      simpa [Function.comp_def] using h (.inr j)
    push_cast at up
    have pay := mid_price up saved W (Sum.map k id)
    have dist := mid_dist cl _ _ _ mid
    have before := path Q (u ∘ Sum.inl) cl (compose sub saved)
    filter_upwards [dist,before,pay] with p step first quote m
    let := m.space
    rw [History]
    refine ⟨_,first m,⟨?_,?_,?_,?_⟩⟩
    · intro x y
      simpa only [shiftSlot_slot] using! step.1 (slot d x) (slot d y)
    · intro x y
      simpa only [shiftSlot_slot] using! step.2.1 (slot d x) (slot d y)
    · intro x z
      simpa only [shiftSlot_slot] using! step.2.2 (slot d x) z
    · intro y j
      let m' := Sum.map (id : I → I) (fun x => slot d (x+y)) ∘ j
      let k' := u ∘ Sum.inl ∘ k
      let l := (Sum.inl : J → J ⊕ Slot ι d) ∘ Sum.elim id g
      let r := (Sum.inl : J → J ⊕ Slot ι d) ∘ Sum.elim id (g ∘ shiftSlot s)
      let z := Sum.map k (id : Slot ι d → Slot ι d) ∘ m'
      have e₀ : u ∘ z =
          Sum.elim k' (fun x => u (.inr (slot d (x+y)))) ∘ j := by
        funext i
        simp only [Function.comp_apply,z,m']
        cases j i <;> rfl
      have e₁ : u ∘ l ∘ z =
          Sum.elim k' (fun x => u (.inl (g (slot d (x+y))))) ∘ j := by
        funext i
        simp only [Function.comp_apply,z,m']
        cases j i <;> rfl
      have e₂ : u ∘ r ∘ z =
          Sum.elim k' (fun x => u (.inl (g (slot d (x+y+s))))) ∘ j := by
        funext i
        simp only [Function.comp_apply,z,m']
        cases j i <;> simp [Sum.map,r,k',shiftSlot_slot]
      have e := quote m'
      rw [e₀,e₁,e₂] at e
      exact e
end FiniteStock
