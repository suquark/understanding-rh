module
public import RH.Prices.Requests.MultiHalf
public import RH.Bounds.Reading.Pages
public import RH.Prices.Supply.Supply
public import RH.Prices.Supply.Registered
public import RH.Prices.Derivation.Joint

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Filter GridApprox Book Schedule Tensor.Tropical.Units OneTarget
open Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K : Type} [Field K] {B : Kit K} {T : Obj K Plane}
variable {S X : Type} [Finite S] [Fintype X]

abbrev readAt (d : Sites T) (r : Replies B d.X) (w : Requests B d.SlotOf) :=
  r.price w ∘ Obj.map d.index

abbrev Card.substitute (t : Card B T) : Plane → Plane :=
  (position ∘ t.a.u) ∘ t.d.index

end Certified.Kit.LocalSheet
end

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]

/-- A finite table, extended by zero outside its entries. -/
structure Table (K : Type) [Field K] where
  price : Obj K Plane → ℝ
  nn : ∀ u, 0 ≤ price u
  zero : price 0 = 0
  one : price 1 = 0

instance : CoeFun (Table K) (fun _ => Obj K Plane → ℝ) := ⟨Table.price⟩
abbrev Assertion (K : Type) [Field K] := Table K → Prop
abbrev Pair (K : Type) [Field K] := Menu K Plane × Menu K Plane

def test (r : Pair K) (p : Table K) :=
  ∀ x ∈ r.1, x ≠ 0 → ∃ y ∈ r.2, y ≠ 0 ∧ p x ≤ p y

/-- A comparison on the original sites. Placement is needed only once,
when this plan is read on a particular finite set. -/
def issued (r : Pair K) : Prop := Derives r.1 r.2

def edgeOK (d : Finset Plane) (p : Table K) :=
  ∀ i ∈ d, ∀ j ∈ d, p (Raw.edge K i j (Fin 2)).obj = dist i j

/-- Once the finitely many sites have been named, evaluate directly on
the given answers. Every comparison uses the same list index w. -/
structure Plan (P : Assertion K) where
  places : Finset Plane
  tests : Finset {q : Pair K // issued q}
  run : ∀ {T : Obj K Plane} (d : Sites T), places ⊆ d.P →
    ∀ r : Replies (ShortFit.allowedKit K) d.X,
      ∀ᶠ w in atTop, ∀ p : Table K, p.price = readAt d r w → (∀ q ∈ tests, test q.val p) → P p

namespace Plan
variable {P Q : Assertion K}

def direct (S : Finset Plane)
    (law : ∀ {T : Obj K Plane} (d : Sites T), S ⊆ d.P →
      ∀ r : Replies (ShortFit.allowedKit K) d.X,
        ∀ᶠ w in atTop, ∀ p : Table K, p.price = readAt d r w → P p) :
    Plan P :=
  ⟨S,∅,fun d sub r => (law d sub r).mono fun _ u p eq _ => u p eq⟩

def simple (h : ∀ p, P p) : Plan P :=
  direct ∅ fun _ _ _ => Eventually.of_forall fun _ p _ => h p

def thenDo (a : Plan P) (h : ∀ p, P p → Q p) : Plan Q := by
  refine ⟨a.places,a.tests,fun d sub r => ?_⟩
  filter_upwards [a.run d sub r] with w u
  exact fun p eq ok => h p (u p eq ok)

def both (a : Plan P) (b : Plan Q) : Plan fun p => P p ∧ Q p := by
  refine ⟨a.places ∪ b.places,a.tests ∪ b.tests,fun d sub r => ?_⟩
  filter_upwards [a.run d (Finset.subset_union_left.trans sub) r,
    b.run d (Finset.subset_union_right.trans sub) r] with w h k
  exact fun p eq ok => ⟨h p eq (fun i hi => ok i (Finset.mem_union_left _ hi)),
    k p eq (fun i hi => ok i (Finset.mem_union_right _ hi))⟩

def all {I : Type*} [Fintype I] {R : I → Assertion K} (a : ∀ i, Plan (R i)) :
    Plan fun p => ∀ i, R i p := by
  let S (i) := (a i).places
  refine ⟨Finset.univ.biUnion S,Finset.univ.biUnion (fun i => (a i).tests),fun d sub r => ?_⟩
  have part (i : I) : S i ⊆ d.P := fun _ hx =>
    sub (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
  filter_upwards [eventually_all.mpr fun i => (a i).run d (part i) r] with w ok
  exact fun p eq yes i => ok i p eq fun q hq => yes q
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩)

/-- Every row already contains the two-letter prices at its sites. -/
def binary (i j : Plane) :
    Plan fun p : Table K => p (Raw.edge K i j (Fin 2)).obj = dist i j := by
  refine direct {i,j} fun d sub r => Eventually.of_forall fun w p eq => ?_
  rw [eq]
  simp only [readAt,Function.comp_apply,← Raw.map_obj,Raw.map_edge,r.two,
    d.site (sub (by simp : i ∈ ({i,j} : Finset Plane))),
    d.site (sub (by simp : j ∈ ({i,j} : Finset Plane)))]

def edges (S : Finset Plane) : Plan (edgeOK (K:=K) S) :=
  (all fun i : S => all fun j : S => binary (K:=K) i j).thenDo
    fun _ ok i hi j hj => ok ⟨i,hi⟩ ⟨j,hj⟩

def mul (x y : Obj K Plane) : Plan fun p => x ≠ 0 → y ≠ 0 → p (x*y) = p x+p y := by
  by_cases hx : x ≠ 0
  case neg => exact simple fun _ n => (hx n).elim
  by_cases hy : y ≠ 0
  case neg => exact simple fun _ _ n => (hy n).elim
  refine direct ∅ fun d _ r => ?_
  filter_upwards [r.mul ((Obj.map_eq_zero d.index _).not.mpr hx)
    ((Obj.map_eq_zero d.index _).not.mpr hy)] with w h
  intro p eq _ _
  simpa only [eq,readAt,Function.comp_apply,map_mul] using h

def res {x y : Obj K Plane} (h : x.Res y) : Plan fun p => p y ≤ p x := by
  refine direct ∅ fun d _ r => ?_
  filter_upwards [r.res (h.map d.index)] with w h
  intro p eq
  rw [eq]
  exact h

/-- Record only the original comparison and its finite derivation. -/
def pair (q : Pair K) (h : issued q) : Plan (test q) :=
  ⟨∅,{⟨q,h⟩},fun _ _ _ => Eventually.of_forall fun _ _ _ ok =>
    ok ⟨q,h⟩ (Finset.mem_singleton_self _)⟩

/-- On a given reply list, each live left item asks for a single right
alternative. The certificate is checked only at this point. -/
lemma compare {T : Obj K Plane} (d : Sites T) (r : Replies (ShortFit.allowedKit K) d.X)
    (q : Pair K) (h : issued q) :
    ∀ᶠ w in atTop, ∀ p : Table K, p.price = readAt d r w → test q p := by
  let Y := Menu.map d.index q.2
  have checked := (Derives.check h).relabel d.index
  have request (x) (hx : x ∈ q.1) :
      ∀ᶠ w in atTop, x ≠ 0 → ∃ y ∈ q.2, y ≠ 0 ∧ readAt d r w x ≤ readAt d r w y := by
    by_cases nx : x ≠ 0
    case neg => exact Eventually.of_forall fun _ n => (nx n).elim
    have n := (Obj.map_eq_zero d.index _).not.mpr nx
    have rule := leaves checked (Menu.mem_map.mpr ⟨x,hx,rfl⟩) n
    filter_upwards [r.choose_entry n Y rule] with w ok
    obtain ⟨_,ht,nt,le⟩ := ok
    obtain ⟨y,hy,rfl⟩ := Menu.mem_map.mp ht
    exact fun _ => ⟨y,hy,(Obj.map_eq_zero _ _).not.mp nt,le⟩
  filter_upwards [(eventually_all_finite q.1.finite).mpr request] with w ok
  intro p eq
  unfold test
  rw [eq]
  exact ok

lemma along (a : Plan P) {T : Obj K Plane} (d : Sites T) (sub : a.places ⊆ d.P)
    (r : Replies (ShortFit.allowedKit K) d.X) :
    ∀ᶠ w in atTop, ∃ p : Table K, p.price = readAt d r w ∧ P p := by
  have valid := (eventually_all_finset a.tests).mpr fun q _ => compare d r q.val q.property
  filter_upwards [a.run d sub r,valid,r.unit] with w h ok unit
  let p : Table K := ⟨readAt d r w,fun _ => r.nn _ _,by simp [readAt,r.zero],
    by simpa [readAt] using unit⟩
  exact ⟨p,rfl,h p rfl fun q hq => ok q hq p rfl⟩

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
