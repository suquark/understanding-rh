module

public import RH.Tensor.Crossing.States
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A state records how many columns have each positive degree.
The total number of columns restores the missing zero multiplicity. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

variable {I : Type*} [Fintype I] {N : ℕ} (u : I → Fin (N+1))

def degreeCount (k : ℕ) := #{j | (u j).val = k}

def profile : State :=
  ⟨(range N).filter (fun i => degreeCount u (i+1) ≠ 0), fun i => degreeCount u (i+1), by
    intro i
    rw [mem_filter,mem_range]
    refine and_iff_right_of_imp ?_
    intro hi
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
    have eq := (mem_filter.mp hj).2
    have lt := (u j).isLt
    rw [eq] at lt
    exact Nat.lt_of_succ_lt_succ lt⟩

lemma profile_range : (profile u).support ⊆ range N := filter_subset _ _

lemma degree_totals (f : ℕ → ℕ) :
    ∑ j, f (u j).val =
      (∑ i ∈ (profile u).support, f (i+1) * profile u i) + f 0 * degreeCount u 0 := by
  have h : ∀ j ∈ (univ : Finset I), (u j).val ∈ range (N+1) :=
    fun j _ => mem_range.mpr (u j).isLt
  rw [← sum_fiberwise_of_maps_to' h f, sum_range_succ']
  simp only [sum_const, smul_eq_mul]
  congr 1
  · symm
    refine (sum_subset (profile_range u) (fun i _ hi => ?_)).trans ?_
    · simp [Finsupp.notMem_support_iff.mp hi]
    · exact sum_congr rfl fun i _ => mul_comm _ _
  · exact mul_comm _ _

lemma profile_weight : weight (profile u) = ∑ j, (u j).val := by
  simpa [weight] using (degree_totals u id).symm

lemma profile_mem (u : I → Fin (Fintype.card I + 1)) :
    profile u ∈ states (((Fintype.card I)^2 : ℕ) : ℤ) := by
  rw [mem_states_nat, profile_weight, pow_two]
  simpa using sum_le_sum (s:=univ) (f:=fun j => (u j).val)
    (g:=fun _ => Fintype.card I) (fun j _ => Nat.le_of_lt_succ (u j).isLt)

def byDegree {R : Type*} [CommMonoid R] (n : ℕ) (f : ℕ → R) (p : State) : R :=
  (∏ i ∈ p.support, f (i+1) ^ p i) * f 0 ^ (n - ∑ i ∈ p.support, p i)

lemma profile_prod {R : Type*} [CommMonoid R] (f : ℕ → R) :
    (∏ j, f (u j).val) = byDegree (Fintype.card I) f (profile u) := by
  have total : Fintype.card I = (∑ i ∈ (profile u).support, profile u i) + degreeCount u 0 :=
    by simpa using degree_totals u (fun _ => 1)
  have h : ∀ j ∈ (univ : Finset I), (u j).val ∈ range (N+1) :=
    fun j _ => mem_range.mpr (u j).isLt
  rw [← prod_fiberwise_of_maps_to' h f, prod_range_succ', byDegree,
    total,Nat.add_sub_cancel_left]
  simp only [prod_const]
  exact congrArg (· * f 0 ^ degreeCount u 0)
    (prod_subset (f:=fun i => f (i+1) ^ profile u i) (profile_range u) (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])).symm

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! In one column, choosing e of the negative terms leaves a scalar
from the right ring depending only on e. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

variable {R S T I : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I]

def layer (a b : I → R) (e : ℕ) : R :=
  ∑ s : Finset I with s.card = e, (∏ i ∈ s, -b i) * (∏ i ∈ sᶜ, a i)

def column (n : ℕ) (c d : S) (e : ℕ) : S := d ^ e * c ^ (n-e)

lemma expandColumn (l : R →+* T) (r : S →+* T) (z : T) (a b : I → R) (c d : S) :
    ∏ i, (l (a i) * r c - z * (l (b i) * r d)) =
      ∑ e : Fin (Fintype.card I + 1), z ^ e.val *
        (l (layer a b e.val) * r (column (Fintype.card I) c d e.val)) := by
  let deg (s : Finset I) : Fin (Fintype.card I + 1) := ⟨s.card,Nat.lt_succ_of_le (card_le_univ s)⟩
  have term (i : I) :
      l (a i) * r c - z * (l (b i) * r d) = z * l (-b i) * r d + l (a i) * r c := by
    rw [sub_eq_add_neg,add_comm,map_neg,mul_neg,neg_mul,mul_assoc]
  simp_rw [term]
  rw [Fintype.prod_add,← sum_fiberwise univ deg]
  refine sum_congr rfl fun e _ => ?_
  have eq (s : Finset I) : deg s = e ↔ s.card = e.val := Fin.ext_iff
  simp only [eq,layer,map_sum,sum_mul,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs := (mem_filter.mp hs).2
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,prod_const,
    card_compl,hs,column,map_mul,map_mul,map_prod,map_prod,map_pow,map_pow]
  ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end

/-! Regroup column degrees by their partition. Both factors are explicit,
including the degree-zero factor from every unselected column. -/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
open Finset

variable {R S T I : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I]

def rows (a b : I → R) : State → R := byDegree (Fintype.card I) (layer a b)

def columns (c d : I → S) (p : State) : S :=
  ∑ u : I → Fin (Fintype.card I + 1) with profile u = p,
    ∏ j, column (Fintype.card I) (c j) (d j) (u j).val

theorem split_eq (l : R →+* T) (r : S →+* T) (z : T) (a b : I → R) (c d : I → S) :
    (∏ i, ∏ j, (l (a i) * r (c j) - z * (l (b i) * r (d j)))) =
      ∑ p ∈ states (((Fintype.card I)^2 : ℕ) : ℤ),
        z ^ weight p * (l (rows a b p) * r (columns c d p)) := by
  rw [prod_comm]
  simp_rw [expandColumn l r z a b]
  rw [Fintype.prod_sum, ← sum_fiberwise_of_maps_to
    (s:=univ) (g:=profile) (fun u _ => profile_mem (I:=I) u)]
  refine sum_congr rfl fun p _ => ?_
  rw [columns,map_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [← (mem_filter.mp hu).2,profile_weight,rows,← profile_prod,prod_mul_distrib,
    prod_mul_distrib,prod_pow_eq_pow_sum,map_prod,map_prod]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Partitions
end
