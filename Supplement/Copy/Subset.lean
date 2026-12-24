module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find

/-! A finite version of the integer cone support argument of Eisenbrand and Shmonin. Rows and weights are ordinary natural numbers. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Permuted

variable {X I : Type} [Fintype I] {K : ℕ}

/-- Two different sublists of a fixed set of K binary vectors have the same sum.
We orient the relation so that the left sublist has an unshared element. -/
theorem subset_collision (f : X → I → ℕ) (binary : ∀ x i, f x i ≤ 1)
    (less : (K+1)^Fintype.card I < 2^K) (U : Finset X) (size : U.card = K) :
    ∃ s ⊆ U, ∃ t ⊆ U, (s \ t).Nonempty ∧
      ∀ i, ∑ x ∈ s, f x i = ∑ x ∈ t, f x i := by
  let P := ↥U.powerset
  let H : P → I → Fin (K+1) := fun s i => ⟨∑ x ∈ s.val, f x i, by
    have sub := mem_powerset.mp s.property
    have t := sum_le_sum (s := s.val) (fun x _ => binary x i)
    simp only [sum_const, smul_eq_mul, mul_one] at t
    exact Nat.lt_succ_of_le (t.trans ((card_le_card sub).trans_eq size))⟩
  have small : Fintype.card (I → Fin (K+1)) < Fintype.card P := by
    simpa only [P,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_powerset,size] using less
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt H small
  have m : ∀ i, ∑ x ∈ a.val, f x i = ∑ x ∈ b.val, f x i :=
    fun i => congrArg Fin.val (congrFun e i)
  have ha := mem_powerset.mp a.property
  have hb := mem_powerset.mp b.property
  by_cases h : a.val ⊆ b.val
  · exact ⟨b.val,hb,a.val,ha,sdiff_nonempty.mpr
      (fun l => ne (Subtype.ext (Subset.antisymm h l))),fun i => (m i).symm⟩
  · exact ⟨a.val,ha,b.val,hb,sdiff_nonempty.mpr h,m⟩

variable [Fintype X]

def supp (c : X → ℕ) := univ.filter (fun x => 0 < c x)

lemma mem_supp {c : X → ℕ} {x : X} : x ∈ supp c ↔ 0 < c x := by simp [supp]

def tally (f : X → I → ℕ) (c : X → ℕ) (i : I) := ∑ x, c x * f x i

omit [Fintype I] in
lemma reduce (f : X → I → ℕ) (c : X → ℕ) (s t : Finset X)
    (hs : s ⊆ supp c) (ht : t ⊆ supp c) (ne : (s \ t).Nonempty)
    (matchSum : ∀ i, ∑ x ∈ s, f x i = ∑ x ∈ t, f x i) :
    ∃ c' : X → ℕ, (supp c').card < (supp c).card ∧ tally f c' = tally f c := by
  obtain ⟨u,hu,hmin⟩ := exists_min_image _ c ne
  obtain ⟨us,ut⟩ := mem_sdiff.mp hu
  let m := c u
  let load (a : Finset X) (x : X) := if x ∈ a then m else 0
  let c' := fun x => c x + load t x - load s x
  have eq (x : X) : c' x + load s x = c x + load t x := by
    apply Nat.sub_add_cancel
    by_cases a : x ∈ s
    · by_cases b : x ∈ t
      · simp [load,a,b]
      · simpa [load,a,b] using hmin x (mem_sdiff.mpr ⟨a,b⟩)
    · simp [load,a]
  refine ⟨c',card_lt_card ⟨?_,?_⟩,?_⟩
  · intro x hx
    by_contra h
    have y := mt mem_supp.mpr h
    have z := mt (@ht x) h
    have hp := mem_supp.mp hx
    simp [c',load,z,Nat.eq_zero_of_not_pos y] at hp
  · intro h
    have p := mem_supp.mp (h (hs us))
    simp [c',load,us,ut,m] at p
  · funext i
    have correction (a : Finset X) : tally f (load a) i = m * ∑ x ∈ a, f x i := by
      simp [tally, load, ite_mul, Finset.mul_sum]
    have e : tally f c' i + tally f (load s) i = tally f c i + tally f (load t) i := by
      simp only [tally,← sum_add_distrib,← add_mul,eq]
    rwa [correction,correction,matchSum,add_left_inj] at e

theorem compress (f : X → I → ℕ) (binary : ∀ x i, f x i ≤ 1)
    (less : (K+1)^Fintype.card I < 2^K) (c : X → ℕ) :
    ∃ c' : X → ℕ, (supp c').card < K ∧ tally f c' = tally f c := by
  let P (n : ℕ) := ∃ a, (supp a).card = n ∧ tally f a = tally f c
  have ex : ∃ n, P n := ⟨_,c,rfl,rfl⟩
  obtain ⟨a,e,t⟩ := Nat.find_spec ex
  refine ⟨a,?_,t⟩
  by_contra! l
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq l
  obtain ⟨s,hs,r,hr,ne,v⟩ := subset_collision f binary less U size
  obtain ⟨b,lt,y⟩ := reduce f a s r (hs.trans sub) (hr.trans sub) ne v
  exact (Nat.find_min ex (lt.trans_eq e)) ⟨b,rfl,y.trans t⟩

end Permuted
end
