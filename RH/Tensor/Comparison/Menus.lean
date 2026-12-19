module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Composition
public import RH.Tensor.Layout.CountableOrder

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier

namespace Menu

variable {x y : Obj K S}

instance : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl

lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2

lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3

lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩

instance (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
instance (m : Menu K S) : Fintype m := m.finite.fintype

instance : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
instance : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)

lemma le_iff {m n : Menu K S} : m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl

@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl

@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl

def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩

@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl

@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl

instance : One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩

lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs

instance : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩

instance : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩

@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m : Menu K S} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx

lemma single_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm

/-- Site map, acting on menus. -/
def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)

@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl

lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

lemma map_single (f : S → S') (hx : x ≠ 0) :
    map f (single x hx) = single (Obj.map f x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton

/-- Bundled-menu transactions. -/
def R (m n : Menu K S) := CertifiedOrder (m : Set (Obj K S)) n

lemma compatible : Tropical.Compatible (R (K := K) (S := S)) where
  of_le := CertifiedOrder.of_sub
  trans h g := CertifiedOrder.trans h g (live _)
  mul_right z h := CertifiedOrder.mul_right h z
  sup_le h g := CertifiedOrder.union h g
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)

end Menu

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
