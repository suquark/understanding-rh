module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Map
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The closed identity on a connected map is certified by counting faces.
A path of protected ports determines the order of the exposed indices. When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

abbrev Plane := ℚ × ℚ

def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1

/-- Twice the signed area, starting from the origin. -/
def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum

def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]

def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v

/-- Flow with given exposed darts (elsewhere, stubs have zero). -/
structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d

/-- Disk identity (used with boundary a duplicate-free list of stubs). -/
def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

theorem Flow.pair {G : Map V} {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]

theorem list_sum_pair {α : Type} (l : List α) (x y : α → ℚ) :
    (l.map (pair x y)).sum = ((l.map x).sum, (l.map y).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

/-- The same linear map routes the two coordinates, both when lifting a
replacement window and when testing the contracted graph. -/
structure OpenLift (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d
  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

/-- Marked port zero, successor at one, predecessor at three.
The unmarked neighbours beyond either end are unrestricted. -/
def PathTest {b : ℕ} (e : Env (Option (Fin b))) : Prop :=
  ∀ i, e.self = some i →
    e.nbr 0 = (some i,0) ∧
    (∀ j : Fin b, i.val+1 = j.val → e.nbr 1 = (some j,3)) ∧
    (∀ j : Fin b, j.val+1 = i.val → e.nbr 3 = (some j,1))

def PathOK {b : ℕ} (G : Map V) (t : V → Option (Fin b)) := ∀ v, PathTest (G.env t v)

/-- The unique start and the two reciprocal checks give each index once. -/
theorem PathOK.each {b : ℕ}
    {G : Map V} {t : V → Option (Fin b)} (ok : G.PathOK t)
    [NeZero b] (one : ∃! v, t v = some 0) (i : Fin b) :
    ∃! v, t v = some i := by
  obtain _|n := b
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => exact one
  | succ i ih =>
    obtain ⟨v,hv,huniq⟩ := ih
    have e := (ok v i.castSucc hv).2.1 i.succ rfl
    refine ⟨(G.flip (v,1)).1,congrArg Prod.fst e,?_⟩
    intro w hw
    have f := (ok w i.succ hw).2.2 i.castSucc rfl
    have edge : G.flip (w,3) = (v,1) :=
      Prod.ext (huniq _ (congrArg Prod.fst f)) (by have := congrArg Prod.snd f; exact this)
    rw [← edge,G.flip_flip]

/-- The terminal row is protected, with the circuit on the inside. -/
structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  path : G.PathOK terminal
  closed : G.Disk []

namespace Panel

variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)

include h in
theorem stub (v : V) (hv : terminal v ≠ none) : G.flip (v,0) = (v,0) := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hv
  have e := (h.path v i hi).1
  exact Prod.ext ((h.each i).unique (congrArg Prod.fst e) hi) (by have := congrArg Prod.snd e; exact this)

def root (i : Fin b) : V := (h.each i).exists.choose

theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec

theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)

theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])

@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])

end Panel

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
