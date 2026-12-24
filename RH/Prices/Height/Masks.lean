module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Restrictions
public import RH.Tensor.Cost.Sums

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

variable {L : Layout S X} {M : Layout S Y}

/-- Sum the local alphabet sizes over nonconstant sites. -/
def maskDegree {A : Type} [Finite A] (D : Layout S A) : ℕ :=
  ∑ s : D.finite_supp.toFinset, Nat.card (D.Leg s)

def localTag (D : Layout S X) (n : ℕ) (z : Fin n → X) (i : D.finite_supp.toFinset) :=
  wordType (D.coord i ∘ z)

abbrev Counts (D : Layout S X) (n : ℕ) := ↥(Set.range (localTag D n))

instance (D : Layout S X) (n : ℕ) : Fintype (Counts D n) :=
  (Set.finite_range (localTag D n)).fintype

def countMask (D : Layout S X) (n : ℕ) (b : Counts D n) (z : Fin n → X) : ℤ := by
  classical
  exact if b = ⟨localTag D n z,z,rfl⟩ then 1 else 0

/-- The list of local count classes depends only on the layout.
Each class is pure, and the same indicators work over every field. -/
theorem local_masks (D : Layout S X) (n : ℕ) :
    Fintype.card (Counts D n) ≤ (n+1) ^ maskDegree D ∧
    (∀ b, (D.pow n).Pure (countMask D n b)) ∧
    (∀ i z, countMask D n i z = 0 ∨ countMask D n i z = 1) ∧
    ∀ (E : Type) [Field E], ∀ k : X → E, D.Pure k → ∃ c : Counts D n → E,
      ∀ z, tpow k n z = ∑ b, c b * countMask D n b z := by
  classical
  let s := D.finite_supp.toFinset
  let tag := localTag D n
  let B := Counts D n
  let rep (b : B) := b.property.choose
  have spec (b : B) : tag (rep b) = b.val := b.property.choose_spec
  let hit (z : Fin n → X) : B := ⟨tag z,z,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · let (i : s) := Fintype.ofFinite (D.Leg i)
    have b := Fintype.card_le_of_injective (fun j : B => j.val) Subtype.val_injective
    simpa [B, maskDegree, s, Fintype.card_pi, Fintype.card_fun, Nat.card_eq_fintype_card,
      Finset.prod_pow_eq_pow_sum] using b
  · intro b
    let gate (i : s) (z : Fin n → X) : ℤ := if b.val i = tag z i then 1 else 0
    refine (Layout.pure_prod (s := Finset.univ) (T := gate) ?_).congr ?_
    · intro i _
      apply Layout.At.pure (s := i.val)
      intro x y h
      have ht : tag x i = tag y i := congrArg wordType
        (funext fun j => (D.coord_eq_iff i.val _ _).mpr (h j))
      simp [gate, ht]
    intro z
    unfold countMask
    split
    · next h => subst b; simp [gate,tag]
    · next h =>
      have : ¬∀ i, b.val i = tag z i := fun e => h (Subtype.ext (funext e))
      obtain ⟨i,hi⟩ := not_forall.mp this
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  · intro i z; unfold countMask; split <;> simp
  intro E _ k hk
  refine ⟨fun b => tpow k n (rep b), fun z => ?_⟩
  rw [Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
    intro b _ hb; simp [countMask,show b ≠ ⟨localTag D n z,z,rfl⟩ from hb])]
  simp only [countMask,hit,tag,ite_true,Int.cast_one,mul_one]
  obtain ⟨r,f,hf,he⟩ := hk.factor s (by simp [s])
  simp only [tpow_apply,he,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ) (t := s)]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨e,h⟩ := perm_of_wordType_eq (congrFun (spec (hit z)) ⟨i,hi⟩)
  exact (Fintype.prod_equiv e.symm _ _ fun j =>
    hf i _ _ ((D.coord_eq_iff i ..).mp (by simpa [hit,Function.comp_apply] using h (e.symm j))))

/-- On a pair of words the local count condition either keeps or drops
the source entry. No coefficient depends on a choice of place or row. -/
def kernel (L : Layout S X) (M : Layout S Y) (n : ℕ) (b : Counts (L.prod M) n)
    (z : (Fin n → X) × (Fin n → Y)) : ℤ :=
  countMask (L.prod M) n b (fun j => (z.1 j, z.2 j))

lemma kernel_pure (n : ℕ) (b : Counts (L.prod M) n) :
    ((L.pow n).prod (M.pow n)).Pure (kernel L M n b) :=
  ((local_masks (L.prod M) n).2.1 b).pull (fun _ _ _ e j => ⟨e.1 j, e.2 j⟩)

lemma kernel_binary (n : ℕ) (b : Counts (L.prod M) n) (z) :
    kernel L M n b z = 0 ∨ kernel L M n b z = 1 :=
  (local_masks (L.prod M) n).2.2.1 b _

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
