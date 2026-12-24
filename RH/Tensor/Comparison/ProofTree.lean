module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.WireGrid.Data.SingleFrame
public import RH.Prices.Supply.Compile
public import RH.Tensor.Cost.Retract
public import RH.Tensor.Cost.Sum

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open scoped Classical
open FiniteStock.WireGrid

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open Filter Topology
open scoped Classical Pointwise
open Menu
open TensorHeight

variable {K S T : Type} [Field K]

/-- The old comparison records all the earlier inequalities tested
at this node. Its data and the new frame are finite. -/
inductive Derives {K : Type} [Field K] : ∀ {S : Type}, Menu K S → Menu K S → Prop where
  | grid {ι I : Type} [Fintype ι] [Nonempty ι] [Fintype I] [NumberField K] [Rows K]
      {V : Menu K I} (d : FiniteStock.Flow.Frame K ι I V)
      (old : Derives (FiniteStock.Flow.lhs d.b.list) (FiniteStock.Flow.rhs d.b.list)) :
      Derives d.out V
  | localMap {S : Type} {X Y : Menu K S} (h : Dominated (X : Set (Obj K S)) Y) : Derives X Y
  | plus {S I X : Type} [Finite I] [Finite X]
      (L : Layout S X) (t : Bool → X → K) (g : I → S) (h : L.supp ⊆ Set.range g)
      (V : Menu K S) (alive : (Raw.of L (∑ j, t j)).obj ≠ 0)
      (v : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj ∈ V) :
      Derives (single (Raw.of L (∑ j, t j)).obj alive) V
  | comp {S : Type} {X Y Z : Menu K S} (h : Derives X Y) (k : Derives Y Z) : Derives X Z
  | extend {S : Type} {X Y : Menu K S} (Z) (h : Derives X Y) : Derives (X*Z) (Y*Z)
  | join {S : Type} {X Y Z : Menu K S} (h : Derives X Z) (k : Derives Y Z) : Derives (X⊔Y) Z
  | reduceAt {S T : Type} [Finite S] [Finite T] {X : Menu K S} {Y : Menu K T}
      {i : S → T} (r : Receipts.Receipt (I:=Bool) i Y)
      (h : Derives (Menu.map i X) Y) : Derives X r.Z
  | place {S T : Type} {X Y : Menu K S} (old : Derives X Y)
      (A : Finset S) (f : S → T) (off : ∀ i ∉ A, ∀ j ∉ A, f i = f j) :
      Derives (Menu.map f X) (Menu.map f Y)

lemma Menu.relocate {X Y : Menu K S} (h : R X Y) (f : S → T) :
    R (Menu.map f X) (Menu.map f Y) := CertifiedOrder.map h f


/-- During induction each completed subtree comes with its consequence
for tensor powers. The proof of `Derives.check` constructs this second
field from the first, including at a grid. -/
structure Cert {K S : Type} [Field K] (X Y : Menu K S) : Prop where
  tree : Derives X Y
  sound : R X Y

lemma Cert.localMap {X Y : Menu K S} (h : Dominated (X : Set (Obj K S)) Y) : Cert X Y :=
  ⟨.localMap h, h.tx⟩

lemma Cert.plus {I X : Type} [Finite I] [Finite X]
    (L : Layout S X) (t : Bool → X → K) (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Menu K S) (alive : (Raw.of L (∑ j, t j)).obj ≠ 0)
    (v : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj ∈ V) :
    Cert (single (Raw.of L (∑ j, t j)).obj alive) V :=
  ⟨.plus L t g h V alive v, tx_sum L t g h _ V.live v⟩

lemma Cert.comp {X Y Z : Menu K S} (h : Cert X Y) (k : Cert Y Z) : Cert X Z :=
  ⟨.comp h.tree k.tree, Menu.compatible.trans h.sound k.sound⟩

lemma Cert.laws : Tropical.Compatible (Cert (K:=K) (S:=S)) where
  of_le h := .localMap (.of_sub h)
  trans h k := .comp h k
  mul_right z h := ⟨.extend z h.tree, Menu.compatible.mul_right z h.sound⟩
  sup_le h k := ⟨.join h.tree k.tree, Menu.compatible.sup_le h.sound k.sound⟩
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact .localMap (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)

lemma Cert.reduce [Finite T] {X : Menu K S} {Y : Menu K T} {i : S → T}
    (r : Receipts.Receipt (I:=Bool) i Y) (h : Cert (Menu.map i X) Y) : Cert X r.Z := by
  let _ := Finite.of_injective i (r.left false).injective
  exact ⟨.reduceAt r h.tree, r.retract h.sound⟩

/-- The same site in two tensors must have the same image. Restrict the
placement to the union of their occupied sets, including both menus. -/
lemma Derives.relabel (f : S → T) {X Y : Menu K S} (h : Derives X Y) :
    Derives (Menu.map f X) (Menu.map f Y) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl empty => exact .place h ∅ f (fun i => isEmptyElim i)
  | inr nonempty =>
    obtain ⟨s⟩ := nonempty
    let ha := (X ⊔ Y).finite.biUnion (fun x _ => x.finite_supp)
    let A := ha.toFinset
    let g (i : S) := if i ∈ A then f i else f s
    have eq (U : Menu K S) (hu : U ≤ X ⊔ Y) : Menu.map f U = Menu.map g U := by
      apply SetLike.coe_injective
      rw [Menu.coe_map,Menu.coe_map]
      apply Set.image_congr
      intro x hx
      apply Obj.map_congr
      intro i hi
      have mem : i ∈ A := ha.mem_toFinset.mpr (Set.mem_biUnion (hu hx) hi)
      exact (ite_eq_left mem).symm
    rw [eq X le_sup_left,eq Y le_sup_right]
    exact .place h A g (by intro i hi j hj; simp [g,hi,hj])

lemma Cert.relabel (f : S → T) {X Y : Menu K S} (h : Cert X Y) :
    Cert (Menu.map f X) (Menu.map f Y) :=
  ⟨h.tree.relabel f, Menu.relocate h.sound f⟩

namespace Menu
def Allowed (i : Menu K S) (t : Finset (Menu K S)) :=
  ∃ ht : t.Nonempty, Cert i (t.sup' ht id)

end Menu

section
variable [Finite S]
namespace Menu

/-- A single common bit per copy gives a certificate at a
positive length k+1. Insert one unused menu factor on the right. -/
lemma sale [Nonempty S] {x : Obj K S} (hx : x ≠ 0) (V : Menu K S) {k : ℕ}
    (r : Cert (single x hx ^ (k+1)) ((V * single (coin K S) coin_ne)^k)) :
    CertifiedSpan (x^(k+1)) ((V : Set (Obj K S))^(k+1) * {(coin K S)^k}) := by
  rw [mul_pow] at r
  have a := (Cert.comp r
    (Cert.laws.mul_right _ (Cert.laws.pow_mono V (Nat.le_succ k)))).sound
  change CertifiedOrder (↑(single x hx ^ (k+1)) : Set (Obj K S))
    ↑(V^(k+1) * (single (coin K S) coin_ne)^k) at a
  simp only [coe_mul, coe_pow, coe_single, Set.singleton_pow] at a
  exact a.buy (Set.mem_singleton _)

end Menu

end

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Certified
open Tensor Schanuel TensorPrice TensorPrice.Menu
open scoped Classical

variable {K S : Type} [Field K]

/-- One primitive rule per nonzero left entry. The right hand side needs
only its nonzero singleton menus, irrespective of whether it included zero. -/
theorem leaves {X Y : Menu K S} (h : Cert X Y)
    {x : Obj K S} (mem : x ∈ X) (hx : x ≠ 0) :
    Allowed (single x hx) (atoms Y) := by
  have all (y) (hy : y ∈ Y) (ny : y ≠ 0) : single y ny ∈ atoms Y :=
    mem_atoms.mpr ⟨y,hy,ny,rfl⟩
  obtain ⟨z,hz,nz⟩ := Y.live
  have ht : (atoms Y).Nonempty := ⟨_,all z hz nz⟩
  let Z := (atoms Y).sup' ht id
  have ge : Dominated (Y:Set (Obj K S)) Z := by
    intro y hy
    by_cases e : y = 0
    · subst y
      exact ⟨z,(Menu.mem_sup' ht).mpr ⟨_,all z hz nz,rfl⟩,Obj.Res.zero _⟩
    exact ⟨y,(Menu.mem_sup' ht).mpr ⟨_,all y hy e,rfl⟩,Obj.Res.refl _⟩
  have sub : (single x hx : Set (Obj K S)) ⊆ X := Set.singleton_subset_iff.mpr mem
  exact ⟨ht,Cert.comp (Cert.laws.of_le (Menu.le_iff.mpr sub)) (Cert.comp h (.localMap ge))⟩

end Certified
end
