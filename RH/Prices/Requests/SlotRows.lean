module
public import RH.Prices.Station.FiniteTests
public import RH.Prices.Derivation.Joint

/-! Exact observations on a prescribed finite list of menu entries, including
all product identities and the specified admissible disjunctions. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet

section
variable {I J : Type*}

lemma every {s : Finset I} {P : I → ℝ → Point J → Prop}
    (h : ∀ i, FiniteTest (P i)) : FiniteTest (fun ε v => ∀ i ∈ s, P i ε v) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{∅},by simp [Fits]⟩
  | @insert i t _ k => exact ((h i).both k).congr (fun _ _ => by simp)

lemma one_of {s : Finset I} {P : I → ℝ → Point J → Prop}
    (h : ∀ i, FiniteTest (P i)) : FiniteTest (fun ε v => ∃ i ∈ s, P i ε v) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i t _ k => exact ((h i).either k).congr (fun _ _ => by simp)

lemma guard (b : Prop) {P : ℝ → Point J → Prop} (h : FiniteTest P) :
    FiniteTest (fun ε v => b → P ε v) := by
  by_cases ok : b
  · exact h.congr (by simp [ok])
  · exact ⟨{∅},by simp [ok,Fits]⟩

end

variable {K I : Type} [Field K]

abbrev Item (K I : Type) [Field K] := Menu K I
abbrev Checks (K I : Type) [Field K] := Finset (Menu K I × Finset (Menu K I))

def paint (s : Finset (Item K I)) (v : Point (↥s)) (m : Item K I) : ℝ :=
  if h : m ∈ s then v ⟨m,h⟩ else 0

lemma paid_coord (s : Finset (Item K I)) (m : Item K I) :
    FinitePrice.Affine (fun v => paint s v m) := by
  by_cases h : m ∈ s
  · simp only [paint,dite_eq_left h]
    exact .coord (⟨m,h⟩ : ↥s)
  simp only [paint,dite_eq_right h]
  exact .const 0

def Tests (X : I → Plane) (s : Finset (Item K I)) (e : Checks K I)
    (ε : ℝ) (v : Item K I → ℝ) : Prop :=
  (∀ i ∈ s, -v i ≤ ε) ∧
  (∀ i ∈ s, ∀ j ∈ s, i*j ∈ s → |v (i*j)-(v i+v j)| ≤ ε) ∧
  (∀ p ∈ e, p.1 ∈ s → p.2 ⊆ s → ∃ j ∈ p.2, v p.1-v j ≤ ε) ∧
  ∀ i j, |v (edgeQuery K i j) - dist (X i) (X j)| ≤ ε

variable [Fintype I]
theorem batch (X : I → Plane) (s : Finset (Item K I)) (e : Checks K I) :
    FiniteTest (fun ε v => Tests X s e ε (paint s v)) := by
  have A := paid_coord s
  unfold Tests
  refine FiniteTest.both (every fun i => (A i).neg.test) ?_
  refine FiniteTest.both (every fun i => every fun j =>
    guard _ (((A (i*j)).sub ((A i).add (A j))).abs_test)) ?_
  refine FiniteTest.both (every fun p => guard _ (guard _
    (one_of fun j => ((A p.1).sub (A j)).test))) ?_
  exact FiniteTest.all fun i => FiniteTest.all fun j =>
    ((A (edgeQuery K i j)).sub (.const _)).abs_test

variable {B : Kit K} {X : I → Plane} {s : Finset (Item K I)} {e : Checks K I}
  {T : Obj K I} {b : ℝ}

def Eligible (B : Kit K) (X : I → Plane) (T : Obj K I) (a : LowerTest K I) :=
  a.T = T ∧ a.Allows (B.rules I).use ∧ Sized a X

/-- Index just this finite set. Every table on the numbered slots gives
the very same values on all the specified products and alternatives. -/
theorem number [Nonempty I]
    (a : ∀ i ∈ s, Menu.Atom i) (edge : ∀ i j, edgeQuery K i j ∈ s)
    (valid : ∀ p ∈ e, (B.rules I).use p.1 p.2) :
    ∃ (T : Numeric.Trial I s.card) (x : Fin s.card → Item K I) (ix : Item K I → Fin s.card),
      Represents B T x ∧ (∀ j ∈ s, x (ix j) = j) ∧
      ∀ z : Fin s.card → ℝ, (∀ i, 0 ≤ z i) →
        (∀ p ∈ T.products, z p.2.2 = z p.1 + z p.2.1) →
        (∀ p ∈ T.tests, ∃ j ∈ p.2, z p.1 ≤ z j) →
        ∀ X η, 0 ≤ η → (∀ i j, |z (T.edge i j) - dist (X i) (X j)| ≤ η) →
          Tests X s e η (paint s (fun i => z (ix i.val))) := by
  let w := s.equivFin
  let x (i : Fin s.card) := (w.symm i).1
  obtain ⟨o⟩ := ‹Nonempty I›
  let ix (j : Menu K I) := if h : j ∈ s then w ⟨j,h⟩ else w ⟨edgeQuery K o o,edge o o⟩
  have left (j) (hj : j ∈ s) : x (ix j) = j := by simp [x,ix,hj]
  have right (t : Finset (Menu K I)) (h : t ⊆ s) : (t.image ix).image x = t := by
    rw [Finset.image_image]
    exact Finset.image_congr (g:=id) (fun i hi => left i (h hi)) |>.trans Finset.image_id
  let tests := (e.filter fun p => p.1 ∈ s ∧ p.2 ⊆ s).image fun p => (ix p.1,p.2.image ix)
  let sums := Finset.univ.filter fun p : Fin s.card × Fin s.card × Fin s.card =>
    x p.2.2 = x p.1 * x p.2.1
  let T : Numeric.Trial I s.card := {
    edge := fun i j => ix (edgeQuery K i j)
    sums := sums.toList
    clauses := tests.toList.map fun p => (p.1,p.2.toList)
    pairs := Finset.univ.toList
    covers := by simp
  }
  have te : T.tests = tests := by
    ext p
    constructor
    · intro h
      obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      change (a.1,a.2.toList.toFinset) = p at eq
      rw [Finset.toList_toFinset,Prod.mk.eta] at eq
      exact eq ▸ Finset.mem_toList.mp ha
    · intro h
      refine Finset.mem_image.mpr ⟨(p.1,p.2.toList),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr h,rfl⟩),?_⟩
      simp
  have su : T.products = sums := Finset.toList_toFinset _
  have ok : Represents B T x := by
    refine ⟨fun i => a _ (w.symm i).2,fun i j => left _ (edge i j),
      fun _ h => (Finset.mem_filter.mp (su ▸ h : _ ∈ sums)).2,?_⟩
    intro p hp
    rw [te] at hp
    obtain ⟨⟨j,t⟩,g,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨mem,hj,ht⟩ := Finset.mem_filter.mp g
    dsimp only at hj ht ⊢
    rw [left _ hj,right t ht]
    exact valid _ mem
  refine ⟨T,x,ix,ok,left,?_⟩
  intro z nn mul test X η he fit
  have read (i) (h : i ∈ s) :
      paint s (fun j => z (ix j.val)) i = z (ix i) := dite_eq_left h
  refine ⟨fun i hi => ?_,?_,?_,fun i j => ?_⟩
  · rw [read _ hi]
    exact (neg_nonpos.mpr (nn _)).trans he
  · intro i hi j hj h
    have eq : (ix i,ix j,ix (i*j)) ∈ T.products := by
      rw [su]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp only;rw [left _ h,left _ hi,left _ hj]⟩
    rw [read _ h,read _ hi,read _ hj,mul _ eq,sub_self,abs_zero]
    exact he
  · rintro ⟨i,t⟩ it h k
    have eq : (ix i,t.image ix) ∈ T.tests := by
      rw [te]
      exact Finset.mem_image.mpr ⟨(i,t),Finset.mem_filter.mpr ⟨it,h,k⟩,rfl⟩
    obtain ⟨l,hl,c⟩ := test _ eq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨j,hj,by rw [read _ h,read _ (k hj)];exact (sub_nonpos.mpr c).trans he⟩
  rw [read _ (edge _ _)]
  exact fit i j

end Certified.Kit.LocalSheet
