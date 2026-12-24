module
public import RH.Geometry.Approximation.Pair
public import RH.Coefficients.Sectors.HeatGrid
public import RH.Coefficients.Sectors.HeatSum
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selecting p jumps of one sign costs at least the first p midpoints.
Subtracting the two counts gives the signed grid point. -/
@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatUnit

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
def jumps (x : Plane) (δ : ℝ) (n : ℕ) : Idx n → Pair :=
  Sum.elim (fun i => ⟨x, -δ * ((i.val:ℝ) + 1/2)⟩)
    (fun i => ⟨-x, -δ * ((i.val:ℝ) + 1/2)⟩)

variable {n : ℕ} {δ : ℝ}

theorem negative (x : Plane) (hd : 0 < δ) (n : ℕ) (i : Idx n) :
    (jumps x δ n i).b < 0 := by
  cases i <;> simp only [jumps, Sum.elim_inl, Sum.elim_inr, neg_mul] <;>
    exact neg_neg_of_pos (by positivity)

private def mids (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, ((i.val:ℝ) + 1/2)

private theorem least (s : Finset (Fin n)) : (s.card:ℝ)^2/2 ≤ mids s := by
  induction s using Finset.induction_on_max with
  | empty => simp [mids]
  | insert i s hi ih =>
    have out : i ∉ s := fun h => (hi i h).false
    have card : s.card ≤ i.val := by
      rw [← Fin.card_Iio]
      exact Finset.card_le_card (fun j hj => Finset.mem_Iio.mpr (hi j hj))
    have len : (s.card:ℝ) ≤ i.val := by exact_mod_cast card
    rw [Finset.card_insert_of_notMem out, Nat.cast_add, Nat.cast_one, mids,
      Finset.sum_insert out]
    unfold mids at ih
    linarith

private theorem first (p : ℕ) (hp : p ≤ n) :
    ∃ s : Finset (Fin n), s.card = p ∧ mids s = (p:ℝ)^2/2 := by
  have all (r : ℕ) : (∑ i : Fin r, ((i.val:ℝ) + 1/2)) = (r:ℝ)^2/2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
      ring
  refine ⟨Finset.univ.map (Fin.castLEEmb hp), by simp, ?_⟩
  rw [mids, Finset.sum_map]
  exact all p

private theorem position (x : Plane) (δ : ℝ) (s : Finset (Idx n)) :
    (∑ i ∈ s, jumps x δ n i).site =
      ((s.toLeft.card:ℝ) - s.toRight.card) • x := by
  rw [← Pair.siteLinear_apply, map_sum, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [Pair.siteLinear_apply,jumps,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, ← neg_smul, ← add_smul, sub_eq_add_neg]

private theorem score (x : Plane) (δ : ℝ) (s : Finset (Idx n)) :
    (∑ i ∈ s, jumps x δ n i).b = -δ * (mids s.toLeft + mids s.toRight) := by
  rw [← Pair.bLinear_apply, map_sum, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp only [Pair.bLinear_apply,jumps,Sum.elim_inl,Sum.elim_inr, mids, mul_add, Finset.mul_sum]

theorem upper (x : Plane) (hd : 0 ≤ δ) (s : Finset (Idx n)) :
    ∃ k : ℤ, |k| ≤ (n:ℤ) ∧
      (∑ i ∈ s, jumps x δ n i).site = (k:ℝ) • x ∧
      (∑ i ∈ s, jumps x δ n i).b ≤ -(δ * (k:ℝ)^2)/2 := by
  have p : s.toLeft.card ≤ n := by simpa using Finset.card_le_univ s.toLeft
  have q : s.toRight.card ≤ n := by simpa using Finset.card_le_univ s.toRight
  refine ⟨(s.toLeft.card:ℤ) - s.toRight.card, abs_le.mpr (by omega), ?_, ?_⟩
  · rw [position, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  · have h : ((s.toLeft.card:ℝ) - s.toRight.card)^2/2 ≤ mids s.toLeft + mids s.toRight := by
      nlinarith [least s.toLeft, least s.toRight,
        show 0 ≤ (s.toLeft.card:ℝ) * s.toRight.card by positivity]
    rw [score, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hd)).trans_eq
      (by ring)

theorem attain (x : Plane) (δ : ℝ) {k : ℤ} (hk : |k| ≤ (n:ℤ)) :
    ∃ s : Finset (Idx n),
      (∑ i ∈ s, jumps x δ n i).site = (k:ℝ) • x ∧
      (∑ i ∈ s, jumps x δ n i).b = -(δ * (k:ℝ)^2)/2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hk
  rcases le_total 0 k with pos|neg
  · obtain ⟨s,hp,hs⟩ := first k.toNat (n:=n) (by omega)
    have e : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg pos
    refine ⟨s.disjSum ∅,?_⟩
    rw [position,score,Finset.toLeft_disjSum,Finset.toRight_disjSum,hp,hs,e]
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero, mids, Finset.sum_empty, add_zero]
    exact ⟨trivial,by ring⟩
  obtain ⟨s,hp,hs⟩ := first (-k).toNat (n:=n) (by omega)
  have e : ((-k).toNat:ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr neg)
  refine ⟨Finset.disjSum ∅ s,?_⟩
  rw [position,score,Finset.toLeft_disjSum,Finset.toRight_disjSum,hp,hs,e]
  simp only [Finset.card_empty,Nat.cast_zero,zero_sub,neg_neg,mids,Finset.sum_empty,zero_add]
  exact ⟨trivial,by ring⟩

open Filter Graded.Word

def charge (l : Plane → ℝ) (x : Plane) (δ : ℝ) (n : ℕ) :=
  ∑ i, wireValue (l (jumps x δ n i).site) (jumps x δ n i).b

theorem charge_eq (l : Plane → ℝ) (x : Plane) (h : l (-x) = l x) (δ : ℝ) (n : ℕ) :
    δ * charge l x δ n = 2 * HeatGrid.sum (l x) δ n := by
  rw [charge,Fintype.sum_sum_type]
  have e (t : ℝ) : wireValue (l x) (-δ * t) = HeatGrid.value (l x) (t * δ) := by
    rw [neg_mul,mul_comm δ]
    rfl
  simp only [jumps, Sum.elim_inl, Sum.elim_inr, h, e, HeatGrid.sum]
  ring

theorem price {Ω : Type*} {G : Filter Ω} {L : Ω → Plane → ℝ}
    (even : ∀ x : Plane, ∀ᶠ u in G, L u (-x) = L u x)
    (x : Plane) (δ : ℝ) (n : ℕ) :
    ∀ᶠ u in G, δ * charge (L u) x δ n = 2 * HeatGrid.sum (L u x) δ n :=
  (even x).mono fun u h => charge_eq (L u) x h δ n

end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatUnit
end
