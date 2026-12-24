import RH.Prices.Height.Inputs
import Mathlib.Data.Finsupp.Multiset

/-! At a fixed list of side tables, a multiset assigns a nonnegative
multiplicity to each boundary tuple. The cap applies to each tuple
separately. The two multisets need not have the same cardinality. -/
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

open Tensor Diagonal Crossing
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

namespace Counts
variable {X J : Type} [Fintype X]

/-- Total signed reading of a histogram against a table. -/
def read (H : X → ℕ) (V : X → ℤ) : ℤ := ∑ x, (H x : ℤ) * V x

private lemma diff {f : X → ℤ} {H H' : X → ℕ}
    (e : ∀ x, f x = (H x : ℤ) - H' x) (V : X → ℤ) :
    f ⬝ᵥ V = 0 ↔ read H V = read H' V := by
  simp only [dotProduct,e,sub_mul,Finset.sum_sub_distrib,sub_eq_zero,read]

/-- Subtract two counts in [0,B], or split an integer in [-B,B]
into its positive and negative parts. Neither step changes B. -/
theorem forms_iff (B : ℕ) (Q : J → X → ℤ) (T : X → ℤ) :
    (∀ f : X → ℤ, (∀ x, |f x| ≤ (B:ℤ)) →
      (∀ j, f ⬝ᵥ Q j = 0) → f ⬝ᵥ T = 0) ↔
    ∀ H H' : X → ℕ, (∀ x, H x ≤ B) → (∀ x, H' x ≤ B) →
      (∀ j, read H (Q j) = read H' (Q j)) → read H T = read H' T := by
  constructor
  · intro test H H' a b same
    let f (x : X) := (H x : ℤ) - H' x
    have e (x) : f x = (H x : ℤ) - H' x := rfl
    exact (diff e T).mp (test f (fun x => abs_le.mpr (by
      have := a x; have := b x; unfold f; omega)) fun j => (diff e _).mpr (same j))
  · intro test f hf zero
    let H (x : X) := (f x).toNat
    let H' (x : X) := (-f x).toNat
    have e (x) : f x = (H x : ℤ) - H' x := by unfold H H'; omega
    have b (x) := abs_le.mp (hf x)
    exact (diff e T).mpr (test H H' (fun x => by have := b x; unfold H; omega)
      (fun x => by have := b x; unfold H'; omega) fun j => (diff e _).mp (zero j))

variable [DecidableEq X]

private lemma read_count (H : Multiset X) (V : X → ℤ) :
    read H.count V = (H.map V).sum := by
  induction H using Multiset.induction_on with
  | empty => simp [read]
  | cons a H ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,← ih]
    simp [read,Multiset.count_cons,add_mul,Finset.sum_add_distrib,add_comm]

theorem multisets_iff (B : ℕ) (Q : J → X → ℤ) (T : X → ℤ) :
    (∀ f : X → ℤ, (∀ x, |f x| ≤ (B:ℤ)) →
      (∀ j, f ⬝ᵥ Q j = 0) → f ⬝ᵥ T = 0) ↔
    ∀ H H' : Multiset X, (∀ x, H.count x ≤ B) → (∀ x, H'.count x ≤ B) →
      (∀ j, (H.map (Q j)).sum = (H'.map (Q j)).sum) → (H.map T).sum = (H'.map T).sum := by
  simp only [forms_iff,← read_count]
  constructor
  · exact fun ok H H' => ok H.count H'.count
  · intro ok H H'
    let bag (h : X → ℕ) := (Finsupp.equivFunOnFinite.symm h).toMultiset
    have e (h) : (bag h).count = h := by ext; simp [bag]
    have ex (h) (x : X) : (bag h).count x = h x := congrFun (e h) x
    simpa only [e,ex] using ok (bag H) (bag H')

end Counts

variable {n m : ℕ}

/-- The tuples are stored in diagonal order ((x₀,x₂),(x₁,x₃)).
The table row contracts them in cyclic order. -/
def hits (H : Multiset (I n)) : ℕ :=
  (H.filter fun x => x.1.1 = x.1.2 ∧ x.2.1 = x.2.2).card

theorem hits_eq (H : Multiset (I n)) : (H.map Y).sum = (hits H : ℤ) := by
  induction H using Multiset.induction_on with
  | empty => simp [hits]
  | cons a H ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases e : a.1.1 = a.1.2 ∧ a.2.1 = a.2.2 <;> simp [hits,Y,e,add_comm]

/-- The list t is fixed before either multiset. Its signed readings
are integers. Only the final target is an unsigned count. -/
def determines (B : ℕ) (t : Fin m → Term n) : Prop :=
  ∀ H H' : Multiset (I n), (∀ x, H.count x ≤ B) → (∀ x, H'.count x ≤ B) →
    (∀ j, (H.map (row (t j))).sum = (H'.map (row (t j))).sum) → hits H = hits H'

theorem determines_iff (B : ℕ) (t : Fin m → Term n) :
    determines B t ↔ ∀ f : I n → ℤ, (∀ x, |f x| ≤ (B:ℤ)) →
      (∀ j, f ⬝ᵥ row (t j) = 0) → f ⬝ᵥ Y = 0 := by
  simp only [Counts.multisets_iff,hits_eq,Int.natCast_inj,determines]

/-- This is the test on a particular list used by the finite search. -/
theorem covers_iff_counts (R : ℕ) (t : Fin m → Term n) :
    Covers R t ↔ determines (2^((R+R+8)*n)) t := by
  rw [determines_iff]
  push_cast
  constructor
  · intro ok f hf
    exact ok fun i => ⟨f i,Finset.mem_Icc.mpr (abs_le.mp (hf i))⟩
  · intro ok g
    exact ok (fun i => (g i).val) fun i => abs_le.mpr (Finset.mem_Icc.mp (g i).property)

def CountTest (D R n : ℕ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → Term n), m ≤ 2^(n/D) ∧ (∀ j, Patch.EntryBits (t j) 0) ∧
    determines (2^((R+R+8)*n)) t

theorem test_iff_counts (D R n : ℕ) : Test D R n ↔ CountTest D R n := by
  unfold Test CountTest
  simp only [determines_iff]
  apply exists_congr
  intro m
  apply exists_congr
  intro t
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun f =>
    imp_congr_left (forall_congr' fun i => by norm_cast)

theorem passes_iff_counts (D R n : ℕ) : passes D R n = true ↔ CountTest D R n :=
  (passes_iff D R n).trans (test_iff_counts D R n)

/-- In the paper's integer list-size convention there is no rounding
loss at the multiples of D used by the obstruction. -/
theorem list_size_iff {D : ℕ} (hD : 0 < D) (div : D ∣ n) :
    m ≤ 2^(n/D) ↔ m^D ≤ 2^n := by
  rw [← pow_le_pow_iff_left₀ (Nat.zero_le m) (Nat.zero_le (2^(n/D))) hD.ne',
      ← pow_mul, Nat.div_mul_cancel div]

/-- Every list admits two multisets with identical signed readings
and different numbers of diagonal matches. The pair may depend on the list. -/
def Collision (D b n : ℕ) : Prop :=
  ∀ (m : ℕ) (t : Fin m → Term n), m^D ≤ 2^n → (∀ j, Patch.EntryBits (t j) 0) →
    ∃ H H' : Multiset (I n), (∀ x, H.count x ≤ 2^(b*n)) ∧ (∀ x, H'.count x ≤ 2^(b*n)) ∧
      (∀ j, (H.map (row (t j))).sum = (H'.map (row (t j))).sum) ∧ hits H ≠ hits H'

theorem not_test_iff_collision {D : ℕ} (R : ℕ) (hD : 0 < D) (div : D ∣ n) :
    ¬ Test D R n ↔ Collision D (R+R+8) n := by
  rw [test_iff_counts]
  unfold CountTest determines Collision
  push Not
  simp only [list_size_iff hD div]

theorem failures_iff_counts {D : ℕ} (R : ℕ) (hD : 0 < D) :
    Failures D R ↔ ∀ step : ℕ, 0 < step → ∀ start : ℕ,
      ∃ a, start ≤ a ∧ Collision D (R+R+8) (D*step*a) := by
  apply forall_congr'
  intro step
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro start
  apply exists_congr
  intro a
  exact and_congr_right fun _ => not_test_iff_collision R hD (by rw [mul_assoc]; exact dvd_mul_right ..)

/-- Reuse the same finite search and return the same first failing index. -/
theorem collision_on {D R step : ℕ} (hD : 0 < D) (hp : 0 < step)
    (start : ℕ) (ks : List ℕ)
    (bad : (∀ a ∈ ks, floorAt D R step start ≤ a → Patch.Layer D R (D*step*a)) → False) :
    ∃ a, firstOn D R step start ks = some a ∧ a ∈ ks ∧ start < a ∧
      Collision D (R+R+8) (D*step*a) := by
  obtain ⟨a,hit,mem,lt,no⟩ := failure_on hD hp start ks bad
  exact ⟨a,hit,mem,lt,(not_test_iff_collision R hD (by rw [mul_assoc]; exact dvd_mul_right ..)).mp no⟩

/-- The strengthened bound works for arbitrary n, without rounding
the size of a list down to a power of two. -/
theorem no_length_iff_collision {D b : ℕ} :
    ¬ TensorBlocks.Side.Passes D b n ↔ Collision D b n := by
  unfold TensorBlocks.Side.Passes Collision
  simp only [← show ∀ m (t : Fin m → Term n),
      determines (2^(b*n)) t ↔ ∀ f : I n → ℤ, (∀ x, |f x| ≤ 2^(b*n)) →
      (∀ j, f ⬝ᵥ row (t j) = 0) → f ⬝ᵥ Y = 0 from
        fun m t => by simpa using determines_iff (2^(b*n)) t]
  unfold determines
  push Not
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
