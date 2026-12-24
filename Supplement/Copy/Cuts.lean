module
public import Supplement.Copy.Dictionary
public import Mathlib.Logic.Equiv.Fintype

/-! One permutation of rows and one of columns for each cut of the sites. The relabellings are allowed to depend on the cut. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Permuted

variable {X Y P : Type}

/-- Keep a first coordinate, permute the other one conditionally on it. -/
def change (f : X → Equiv.Perm Y) : Equiv.Perm (X × Y) where
  toFun p := (p.1, f p.1 p.2)
  invFun p := (p.1, (f p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def exchange (f : Y → Equiv.Perm X) : Equiv.Perm (X × Y) where
  toFun p := (f p.2 p.1, p.2)
  invFun p := ((f p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- On the side without the complete assignment, there can be any
combination of the key, the word and the output. Fixed dummy entries
keep a common alphabet for all eight cases. -/
def row (a : X → Equiv.Perm Y) (x₀ : X) (y₀ : Y) (i j k : Bool) (p : X × Y) :=
  (if i then p.1 else x₀, if j then p.2 else y₀, if k then a p.1 p.2 else y₀)

def relabel (a b : X → Equiv.Perm Y) : Equiv.Perm (X × Y × Y) :=
  change fun x => Equiv.prodCongr (Equiv.refl Y) ((a x).symm.trans (b x))

theorem row_matching [Fintype X] [DecidableEq Y] (a b : X → Equiv.Perm Y)
    (eq : ∀ y z, Fintype.card {x // a x y = z} = Fintype.card {x // b x y = z})
    (x₀ : X) (y₀ : Y) (i j k : Bool) :
    ∃ (u : Equiv.Perm (X × Y)) (r : Equiv.Perm (X × Y × Y)),
      ∀ p, r (row a x₀ y₀ i j k p) = row b x₀ y₀ i j k (u p) := by
  cases k
  · exact ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl⟩
  cases i
  · let t (y z : Y) := Fintype.equivOfCardEq (eq y z)
    let l (y : Y) : Equiv.Perm X := Equiv.ofFiberEquiv (t y)
    have h (x : X) (y : Y) : b (l y x) y = a x y := Equiv.ofFiberEquiv_map (t y) x
    refine ⟨exchange l,Equiv.refl _,fun p => ?_⟩
    simp [row,exchange,h]
  cases j
  · refine ⟨change (fun x => (a x).trans (b x).symm),Equiv.refl _,fun p => ?_⟩
    simp [row,change]
  · refine ⟨Equiv.refl _,relabel a b,fun p => ?_⟩
    simp [relabel,change,row]

/-- Column labels contain p at the origin and any further observations c p.
Unused labels give zero rows or columns. -/
def entry {R C : Type} (r : P → R) (c : P → C) (l : R) (v : P × C) : ℕ :=
  if l = r v.1 ∧ v.2 = c v.1 then 1 else 0

theorem matching_matrix {R C : Type} {r r' : P → R}
    (u : Equiv.Perm P) (v : Equiv.Perm R) (h : ∀ p, v (r p) = r' (u p))
    (c c' : P → C) :
    ∃ w : Equiv.Perm (P × C), ∀ i j, entry r c i j = entry r' c' (v i) (w j) := by
  let s := fun p => Equiv.swap (c p) (c' (u p))
  let w := (change s).trans (Equiv.prodCongr u (Equiv.refl C))
  refine ⟨w,fun i j => ?_⟩
  have g : (w j).2 = c' (w j).1 ↔ j.2 = c j.1 := by
    have hs : s j.1 (c j.1) = c' (u j.1) := Equiv.swap_apply_left ..
    change s j.1 j.2 = c' (u j.1) ↔ _
    rw [← hs,Equiv.apply_eq_iff_eq]
  have m : v i = r' (w j).1 ↔ i = r j.1 := by
    change v i = r' (u j.1) ↔ _
    rw [← h,Equiv.apply_eq_iff_eq]
  simp only [entry,g,m]

def Single {n : ℕ} (σ : Sorting n → Sorting n) : Prop :=
  ∀ y z : Word n, Fintype.card {π : Sorting n // act π y = z} =
    Fintype.card {π : Sorting n // act (σ π) y = z}

/-- Merge equal labels or put back unused rows. Only equality of the
observed tuples on actual assignments matters. -/
theorem perm_of_fibres [Finite P] {R : Type} (a b : P → R)
    (h : ∀ p q, a p = a q ↔ b p = b q) :
    ∃ v : Equiv.Perm R, ∀ p, v (a p) = b p := by
  let t : Set.range a → P := fun x => x.property.choose
  have et (x : Set.range a) : a (t x) = x.val := x.property.choose_spec
  have inj : Function.Injective (fun x : Set.range a => b (t x)) := by
    intro x y e
    exact Subtype.ext ((et x).symm.trans (((h _ _).mpr e).trans (et y)))
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair
    (fun x : Set.range a => x.val) (fun x => b (t x)) Subtype.val_injective inj
  refine ⟨v,fun p => ?_⟩
  let x : Set.range a := ⟨a p,p,rfl⟩
  exact (hv x).trans ((h _ _).mp (et x))

/-- The original key and any other column-side records can be retained.
The two permutations may be chosen afresh for each bipartition. -/
def Matched {n : ℕ} (σ : Sorting n → Sorting n) : Prop :=
  ∀ (i j k : Bool) (R C : Type) (a b : (Sorting n × Word n) → R)
      (c c' : (Sorting n × Word n) → C),
    (∀ p q, a p = a q ↔ row act (Equiv.refl _) 0 i j k p = row act (Equiv.refl _) 0 i j k q) →
    (∀ p q, b p = b q ↔ row (act ∘ σ) (Equiv.refl _) 0 i j k p =
                         row (act ∘ σ) (Equiv.refl _) 0 i j k q) →
    ∃ (v : Equiv.Perm R) (w : Equiv.Perm ((Sorting n × Word n) × C)),
      ∀ l t, entry a c l t = entry b c' (v l) (w t)

theorem matching_of_counts {n : ℕ} {σ : Sorting n → Sorting n}
    (counts : Single σ) : Matched σ := by
  intro i j k R C a b c c' ha hb
  obtain ⟨u,v,h⟩ := row_matching act (act ∘ σ) counts (Equiv.refl _) 0 i j k
  obtain ⟨r,e⟩ := perm_of_fibres a (fun p => b (u p)) (by
    intro p q
    rw [ha, hb, ← h, ← h, Equiv.apply_eq_iff_eq])
  exact ⟨r,matching_matrix u r e c c'⟩

theorem identical_cuts (n : ℕ) :
    ∃ σ : Sorting n → Sorting n, (univ.image σ).card ≤ 8^n ∧
      Single σ ∧ Matched σ := by
  obtain ⟨σ,bound,counts⟩ := sparse_permutations n
  exact ⟨σ,bound,counts,matching_of_counts counts⟩

end Permuted
end
