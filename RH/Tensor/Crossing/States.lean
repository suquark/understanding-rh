module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-! The coordinate s i counts parts of size i+1. A weight bound B gives
an explicit finite box, even when B is zero or negative. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

abbrev State := ℕ →₀ ℕ

def weight (s : State) : ℕ := ∑ i ∈ s.support, (i+1) * s i

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]

theorem weight_le (s : State) (i : ℕ) : (i+1)*s i ≤ weight s := by
  by_cases h : i ∈ s.support
  · exact single_le_sum (f := fun i => (i+1)*s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

theorem count_le (s : State) (i : ℕ) : s i ≤ weight s :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (weight_le s i)

theorem support_lt {s : State} {i : ℕ} (h : i ∈ s.support) : i < weight s :=
  (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))).trans
    (weight_le s i)

theorem weight_eq {s : State} {B : ℕ} (h : weight s ≤ B) :
    weight s = ∑ i : Fin B, (i.val+1)*s i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i+1)*s i)]
  refine sum_subset (fun i hi => mem_range.mpr ((support_lt hi).trans_le h)) ?_
  exact fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi]

abbrev Box (B : ℕ) := Fin B → Fin (B+1)

def pad {B : ℕ} (a : Box B) (i : ℕ) := if h : i < B then (a ⟨i,h⟩).val else 0

def unpack {B : ℕ} (a : Box B) : State :=
  ⟨(range B).filter fun i => pad a i ≠ 0, pad a, by
    intro i
    rw [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun ne => by
      by_contra hn
      exact ne (dite_eq_right hn))⟩

@[simp] theorem unpack_fin {B : ℕ} (a : Box B) (i : Fin B) : unpack a i.val = (a i).val := by
  change pad a i.val = _
  simp [pad,i.isLt]

def states (B : ℤ) : Finset State :=
  (univ.image (@unpack B.toNat)).filter fun s => (weight s : ℤ) ≤ B

@[simp] theorem mem_states {B : ℤ} {s : State} : s ∈ states B ↔ (weight s : ℤ) ≤ B := by
  rw [states,mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  have hs : weight s ≤ B.toNat := by omega
  let a : Box B.toNat := fun i => ⟨s i.val, Nat.lt_succ_of_le ((count_le s i).trans hs)⟩
  refine mem_image.mpr ⟨a,mem_univ _,?_⟩
  ext i
  change pad a i = s i
  by_cases hi : i < B.toNat
  · rw [pad,dite_eq_left hi]
  · rw [pad,dite_eq_right hi]
    exact (Finsupp.notMem_support_iff.mp (fun e => hi ((support_lt e).trans_le hs))).symm

@[simp] theorem mem_states_nat {B : ℕ} {s : State} : s ∈ states B ↔ weight s ≤ B := by
  rw [mem_states, Int.ofNat_le]

def population (B : ℕ) : ℕ := (states B).card

lemma pop_pos (B : ℕ) : 0 < population B := card_pos.mpr ⟨0, by simp⟩

lemma pop_mono : Monotone population := by
  intro A B le
  exact card_le_card fun _ h => mem_states_nat.mpr ((mem_states_nat.mp h).trans le)

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! Place the multiplicity of size i+1 in row r at size q*i+r+1.
The new size is at most q*(i+1), and division by q recovers the old row. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

variable {q : ℕ}

def stripe (x : Fin q → State) (r : Fin q) :=
  (x r).support.image (fun i => q*i + r.val)

def unweave (x : Fin q → State) (j : ℕ) : ℕ :=
  if h : 0 < q then x ⟨j % q, Nat.mod_lt _ h⟩ (j/q) else 0

private lemma read_slot (x : Fin q → State) (r : Fin q) (i : ℕ) :
    unweave x (q*i + r.val) = x r i := by
  have h : 0 < q := Nat.zero_lt_of_lt r.isLt
  simp [unweave,h,Nat.mul_add_div h,Nat.mod_eq_of_lt r.isLt,
    Nat.div_eq_of_lt r.isLt]

def weave (x : Fin q → State) : State :=
  ⟨univ.biUnion (stripe x), unweave x, by
    intro j
    constructor
    · intro h
      obtain ⟨r,_,hs⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact (read_slot x r i).symm ▸ Finsupp.mem_support_iff.mp hi
    · intro ne
      by_cases h : 0 < q
      · rw [unweave,dite_eq_left h] at ne
        exact mem_biUnion.mpr ⟨⟨j%q,Nat.mod_lt j h⟩, mem_univ _,
          mem_image.mpr ⟨j/q,Finsupp.mem_support_iff.mpr ne,Nat.div_add_mod j q⟩⟩
      · exact (ne (dite_eq_right h)).elim⟩

@[simp] theorem weave_apply (x : Fin q → State) (r : Fin q) (i : ℕ) :
    weave x (q*i + r.val) = x r i := read_slot x r i

theorem weave_inj : Function.Injective (@weave q) := by
  intro x y e
  funext r
  ext i
  rw [← weave_apply x, ← weave_apply y, e]

theorem weave_weight (x : Fin q → State) :
    weight (weave x) ≤ q * ∑ r, weight (x r) := by
  have decode {r s : Fin q} {i j : ℕ} (e : q*i + r.val = q*j + s.val) :
      r = s ∧ i = j := by
    have g := congrArg (· % q) e
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at g
    exact ⟨Fin.ext g,Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)⟩
  have disj : (↑(univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint (stripe x) := by
    intro r _ s _ ne
    apply disjoint_left.mpr
    intro a hr hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    obtain ⟨j,_,e⟩ := mem_image.mp hs
    exact ne (decode e).1.symm
  change (∑ i ∈ univ.biUnion (stripe x), (i+1)*weave x i) ≤ _
  rw [sum_biUnion disj,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [stripe,sum_image (fun _ _ _ _ e => (decode e).2),weight,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [weave_apply,← mul_assoc,mul_add,mul_one]
  exact Nat.mul_le_mul_right _ (by omega)

theorem population_pack (q B : ℕ) :
    population B ^ q ≤ population (q^2 * B) := by
  let U := Fin q → ↥(states B)
  let data (x : U) (r : Fin q) := (x r).val
  have cost (x : U) : weight (weave (data x)) ≤ q^2 * B := by
    have h : ∑ r, weight (data x r) ≤ q*B := calc
      _ ≤ ∑ _ : Fin q, B := sum_le_sum fun i _ => mem_states_nat.mp (x i).property
      _ = _ := by simp
    simpa only [sq,mul_assoc] using (weave_weight _).trans (Nat.mul_le_mul_left q h)
  let enc : U → ↥(states ((q^2*B:ℕ):ℤ)) := fun x => ⟨_,mem_states_nat.mpr (cost x)⟩
  have inj : Function.Injective enc := by
    intro x y e
    have same : data x = data y := weave_inj (congrArg Subtype.val e)
    exact funext fun i => Subtype.ext (congrFun same i)
  simpa [U,population,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
