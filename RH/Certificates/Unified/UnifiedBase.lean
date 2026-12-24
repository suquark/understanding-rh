-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.P13Table
public import RH.Prices.Compatibility.H17Wires
public import RH.Bounds.Demand.GridLaw

/-! What has to be read at rational sites? A target is specified by a
finite set of places, an array on the grid, the sum of the absolute values
of its integer entries and the factor by which this task divides its global readings. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
open Setting FiniteRows
variable {K : Subfield ℂ}

def index (a : Plane) : Grid := Function.invFun Survey.site a
def snap := Survey.site ∘ index
def fixed (a : Plane) := snap a = a
def gridColumn (x : Obj K Plane) := Obj.map snap x = x

private lemma site_inj : Function.Injective Survey.site := by
  intro x y h
  funext i
  have eq : (x i:ℝ) = (y i:ℝ) := congrArg (fun z : Plane => z i) h
  exact_mod_cast eq

lemma site_fixed (a : Grid) : fixed (Survey.site a) :=
  congrArg Survey.site (Function.leftInverse_invFun site_inj a)

lemma fixed_iff {a : Plane} : fixed a ↔ ∀ i : Fin 2, ∃ q : ℚ, a i = (q:ℝ) := by
  constructor
  · intro h i
    exact ⟨index a i,congrArg (fun w : Plane => w i) h.symm⟩
  intro h
  choose b hb using h
  have eq : a = Survey.site b := by ext i; exact hb i
  rw [eq]
  exact site_fixed _

lemma rat_iff {B : Finset Plane} : RationalSites B ↔ ∀ a ∈ B, fixed a :=
  forall_congr' fun _ => forall_congr' fun _ => fixed_iff.symm

lemma union {B D : Finset Plane} (b : RationalSites B) (d : RationalSites D) :
    RationalSites (B ∪ D) := by
  intro x hx
  exact (Finset.mem_union.mp hx).elim (b x) (d x)

lemma union_all {I : Type*} [Fintype I] (B : I → Finset Plane) (b : ∀ i, RationalSites (B i)) :
    RationalSites (Finset.univ.biUnion B) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
  exact b i x hi

lemma on_grid {X : Type} [Finite X] {B : Finset Plane} (rat : RationalSites B)
    {L : Layout Plane X} (loc : L.supp ⊆ B) (T : X → K) :
    gridColumn (ticket L T) := by
  have eq : L.map snap = L := by
    refine (L.map_congr (g:=id) ?_).trans L.map_id
    exact fun _ h => rat_iff.mp rat _ (loc h)
  change Obj.map snap (Raw.of L T).obj = _
  rw [← Raw.map_obj]
  change (Raw.of (L.map snap) T).obj = _
  rw [eq]

lemma as_grid {x : Obj K Plane} (hx : gridColumn x) : Watch.place (Obj.map index x) = x := by
  rw [Watch.place,Obj.map_map]
  exact hx

lemma placed (x : GridObj K) : gridColumn (Watch.place x) := by
  have eq : snap ∘ Survey.site = Survey.site := funext site_fixed
  rw [gridColumn,Watch.place,Obj.map_map,eq]

lemma s_wire {a b : Plane} (fa : fixed a) (fb : fixed b) :
    gridColumn (segment K (a,b)) := by
  have s : RationalSites {a,b} := rat_iff.mpr (by simpa using And.intro fa fb)
  apply on_grid s
  exact (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp))))

variable [NumberField K]
abbrev Core (K : Subfield ℂ) [NumberField K] := Finset (FinPlace K) × GridObj K × ℕ

def actual (d : Core K) : Prop :=
  ∃ (B : Finset Plane) (X : Type) (_ : Finite X)
      (L : Layout Plane X) (z : X → ℤ), RationalSites B ∧ L.supp ⊆ B ∧
    (fun x => (z x:K)) ≠ 0 ∧
    Watch.place d.2.1 = ticket L (fun x => (z x:K)) ∧ d.2.2 = Charges.mass z

structure Task (K : Subfield ℂ) [NumberField K] where
  val : Core K
  prop : actual val
  rate : ℚ
  rate_pos : 0 < rate

theorem Task.ext {d e : Task K} (h : d.val = e.val) (q : d.rate = e.rate) : d = e := by
  cases d
  cases e
  congr

def Task.hat (d : Task K) (H : Page K) : Page K := fun x => H x / (d.rate:ℝ)

theorem Task.rate_real (d : Task K) : 0 < (d.rate : ℝ) := by
  exact_mod_cast d.rate_pos

abbrev Task.primes (d : Task K) := d.val.1
abbrev Task.target (d : Task K) := Watch.place d.val.2.1
abbrev Task.mass (d : Task K) := d.val.2.2

def hits (q : LocalTest (Obj K Plane)) := q.map (Obj.map snap) = q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
