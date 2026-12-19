module
public import RH.Prices.Layer.TreeHistory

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

variable [Fintype I] {d : ℕ} {X V : Type} [Fintype V]

def Remote (p : Price K X) (c : Trial K ι) (r b : Batch)
    (a : ι → X) (y : (ι → ℕ) → ι → X) : Prop :=
  ∀ W ∈ c.tests, ∀ x, (N r b:ℝ)*p (Obj.map (y x) W.1) ≤ r.h*p (Obj.map a W.1)

/-- Apply the last insertion to the prescribed remote tests. The same
insertion supplies the old-site map and all the chord endpoints. -/
theorem samples (A : Rows K I) (W : Obj K V) (c : Trial K ι) (f : Slot ι d → I)
    (a : ι → I) (ss : List (ι → ℕ)) (r b : Batch) :
    ∃ (X : Type) (_ : Fintype X) (Q : Rows K X) (e : I → X) (g : Mesh ι X),
      Preserves A.rows e Q.rows ∧ Settled Q.rows id ∧
      ∀ᶠ p in Q.rows, ∃ h : IsPseudo (distTable p),
        letI := h.space
        ∃ Z : SlabSamples (fun x => e (f (slot d x))) (e ∘ a) ss (Frame.time r b) (MidCost p e W),
          Z.g = g ∧ Remote p c r b (e ∘ a) Z.y := by
  obtain ⟨J,_,B,k,g,old,path⟩ := replay A W f ss
  let l := fun z : Slot ι d × ι => g z.1
  let v := fun z : Slot ι d × ι => k (a z.2)
  obtain ⟨t,ht,eq⟩ := time_rat r b
  let τ := (Frame.time r b : ℝ)
  have time_pos : 0 < τ := div_pos r.hpos (by exact_mod_cast N_pos r b)
  have pos : 0 < τ^3 := by positivity
  have unit : τ ∈ Set.Icc 0 1 := (Frame.time r b).2
  obtain ⟨Q,cl,ins,up,pts⟩ := add B l v t ht
  let x : Slot ι d → J ⊕ Slot ι d × ι := fun i => .inl (g i)
  let u : ι → J ⊕ Slot ι d × ι := fun j => .inl (k (a j))
  let y : Slot ι d → ι → J ⊕ Slot ι d × ι := fun i j => .inr (i,j)
  have along (i : Slot ι d) (j : ι) :
      Q.sees fun d => Between d (x i) (u j) (y i j) τ := by
    change Q.sees fun d => Between d (x i) (u j) (y i j) (Frame.time r b)
    rw [← eq]
    exact pts.mono fun _ h => h (.inr (i,j))
  have chord := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun z =>
      (sharp_of_settled cl).joint unit (along i j) (along i z)
  have sq := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventually_all.mpr fun z =>
      Q.square (x i) (u j) (y i j) z unit (along i j) _ pos
  have rem : ∀ᶠ p in Q.rows, ∀ H ∈ c.tests, ∀ i,
      (N r b:ℝ)*p (Obj.map (y i) H.1) ≤ r.h*p (Obj.map u H.1) := by
    refine (eventually_all_finset _).mpr fun H _ => eventually_all.mpr fun i => ?_
    filter_upwards [up (Obj.map (y i) H.1),colocate Q H.1 (x i)] with p w z
    rw [Obj.map_map,Obj.map_map] at w
    change p _ ≤ (1-(t:ℝ))*p (Obj.map (fun _ => x i) H.1)+(t:ℝ)*p (Obj.map u H.1) at w
    rw [z,mul_zero,zero_add,eq] at w
    have h := mul_le_mul_of_nonneg_left w (show (0:ℝ) ≤ N r b by positivity)
    rw [← mul_assoc,Frame.n_mul_time] at h
    exact h
  refine ⟨_,inferInstance,Q,Sum.inl ∘ k,fun z => x (slot d z),compose old ins,cl,?_⟩
  filter_upwards [Q.meaning,path Q Sum.inl cl ins,chord,sq,rem] with p m seq distg cn paid
  let := m.space
  refine ⟨m,⟨_,fun z => y (slot d z),seq m,⟨?_,?_⟩⟩,rfl,?_⟩
  · intro z i j
    have h := distg (slot d z) i j
    have id : distTable p (x (slot d z)) (x (slot d z)) = 0 := dist_self (x (slot d z))
    rw [id,mul_zero,zero_add] at h
    exact h
  · intro z i j
    have h := cn (slot d z) i j
    unfold sqBound at h
    rw [mul_comm τ (1-τ)] at h
    exact h
  · exact fun H h z => paid H h (slot d z)
end FiniteStock
