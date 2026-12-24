module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Duality.Close
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open MeshCircle MeshFourier
variable {I J : Type} [Fintype I] [Fintype J]

private def wave (M : ℕ) (a : ℤ) := phase (-(a : ℝ) / M)

private lemma wave_add (M : ℕ) (a b : ℤ) :
    wave M (a+b) = wave M a * wave M b := by
  unfold wave
  rw [Int.cast_add, neg_add, add_div, phase_add]

private lemma wave_congr {M : ℕ} [NeZero M] {a b : ℤ} (h : (a : ZMod M) = (b : ZMod M)) :
    wave M a = wave M b := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  rw [show b = a + (M:ℤ) * k by omega, wave_add]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have : wave M ((M:ℤ)*k) = 1 := by
    refine (phase_eq_one_iff _).mpr ⟨-k,?_⟩
    push_cast
    field_simp
  rw [this,mul_one]

private lemma wave_pair (M : ℕ) (f x : I → ℤ) :
    phase (angle f (fun i => -(x i:ℝ) / M)) = wave M (f ⬝ᵥ x) := by
  simp only [wave, angle, dotProduct, Int.cast_sum, Int.cast_mul, mul_div_assoc', mul_neg,
    ← Finset.sum_div, Finset.sum_neg_distrib]

private lemma dot_mod (M : ℕ) (f : I → ℤ) {x y : I → ℤ}
    (h : ∀ i, (x i : ZMod M) = (y i : ZMod M)) :
    ((f ⬝ᵥ x : ℤ) : ZMod M) = ((f ⬝ᵥ y : ℤ) : ZMod M) := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, h]

/-- A phase equal to one forces exact vanishing on each short test. -/
private lemma wave_zero {M : ℕ} [NeZero M] {a : ℤ}
    (h : wave M a = 1) (ha : |(a:ℝ)| < M) : a = 0 := by
  obtain ⟨k,hk⟩ := (phase_eq_one_iff _).mp h
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have small : |(k : ℝ)| < 1 := by
    rw [← hk, abs_div, abs_neg, abs_of_pos hm, div_lt_iff₀ hm, one_mul]
    exact ha
  have tiny : |k| < 1 := by exact_mod_cast small
  rw [abs_lt] at tiny
  have kz : k = 0 := by omega
  apply Int.cast_injective (α := ℝ)
  simpa [kz] using (div_eq_iff hm.ne').mp hk

private def rows (M : ℕ) (X : J → I → ℤ) (g : J → ZMod M) (i : I) : ℤ :=
  ∑ j, ((g j).val : ℤ) * X j i

omit [Fintype I] in
private lemma rows_add {M : ℕ} [NeZero M] (X : J → I → ℤ)
    (g h : J → ZMod M) (i : I) :
    (rows M X (g+h) i : ZMod M) = ((rows M X g + rows M X h) i : ZMod M) := by
  simp only [rows, Pi.add_apply, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, add_mul, Finset.sum_add_distrib]

omit [Fintype I] in
private lemma rows_single {M : ℕ} [NeZero M] [DecidableEq J] (X : J → I → ℤ)
    (j : J) (i : I) :
    (rows M X (Pi.single j 1) i : ZMod M) = (X j i : ZMod M) := by
  simp [rows, Int.cast_sum, Pi.single_apply]

/-- One simultaneous division. Taking P = h*S gives the bound d*S
on the sum of the absolute remainders and P/2 in each coordinate. -/
public theorem finite_division (X : J → I → ℤ) (Y : I → ℤ)
    (P a : ℤ) (hp : 0 < P) (h : ℕ) (hh : 2 ≤ h)
    (size : ∀ j, (h:ℝ) * ∑ i, |(X j i:ℝ)| ≤ (P:ℝ))
    (test : ∀ f : I → ℤ, (∀ i, |(f i:ℝ)| < h) →
      (∀ j, f ⬝ᵥ X j = 0) → f ⬝ᵥ Y = 0) :
    ∃ (c : J → ℤ) (d r : I → ℤ), (∀ j, 0 ≤ c j ∧ c j < P) ∧
      (∀ i, a*Y i = (∑ j, c j * X j i) + P*d i + r i) ∧
      (∑ i, |(r i:ℝ)|) ≤ P * ((Fintype.card I:ℝ) / h) ∧
      ∀ i, |(r i:ℝ)| ≤ (P:ℝ)/2 := by
  classical
  let M := P.toNat
  have Mz : (M:ℤ) = P := Int.toNat_of_nonneg hp.le
  have Mpos : 0 < M := by exact_mod_cast (show 0 < (M:ℤ) by rwa [Mz])
  let _ : NeZero M := ⟨Mpos.ne'⟩
  have Meq : (M:ℝ) = (P:ℝ) := by exact_mod_cast Mz
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  let u (g : J → ZMod M) (i : I) := -(rows M X g i : ℝ) / M
  let t (i : I) := (a:ℝ)*(Y i:ℝ) / M
  have hu (f : I → ℤ) (g b : J → ZMod M) :
      phase (angle f (u (g+b))) = phase (angle f (u g)) * phase (angle f (u b)) := by
    simp only [u, wave_pair]
    have e := wave_congr (dot_mod M f (x := rows M X (g+b))
      (y := rows M X g + rows M X b) (rows_add X g b))
    rwa [dotProduct_add, wave_add] at e
  have ht (f : I → ℤ) (short : ∀ i, |(f i:ℝ)| < h)
      (triv : ∀ g, phase (angle f (u g)) = 1) : phase (angle f t) = 1 := by
    have kill (j : J) : f ⬝ᵥ X j = 0 := by
      apply wave_zero (M := M)
      · have e := triv (Pi.single j 1)
        simp only [u, wave_pair] at e
        exact (wave_congr (dot_mod M f (x := rows M X (Pi.single j 1))
          (y := X j) (rows_single X j))).symm.trans e
      · have bnd (i : I) : |(f i:ℝ)| ≤ (h:ℝ)-1 := by
          have hj : |f i| < (h:ℤ) := by exact_mod_cast short i
          exact_mod_cast (show |f i| ≤ (h:ℤ)-1 from by omega)
        simp only [dotProduct,Int.cast_sum,Int.cast_mul]
        calc
          _ ≤ ∑ i, ((h:ℝ)-1) * |(X j i : ℝ)| := by
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (bnd i) (abs_nonneg _)
          _ < _ := by
            rw [← Finset.mul_sum, Meq]
            have low := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => abs_nonneg (X j i:ℝ))
            rcases low.eq_or_lt with e|e
            · rw [← e,mul_zero]; exact hp'
            linarith only [size j,e]
    have pair := test f short kill
    have e : angle f t = (a:ℝ)*((f ⬝ᵥ Y:ℤ):ℝ)/M := by
      simp only [angle, t, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e,pair,Int.cast_zero,mul_zero,zero_div,phase_zero]
  obtain ⟨g,d,total,each⟩ := MeshFourier.close u t hh (by ext i; simp [u,rows]) hu ht
  let r := fun i => a*Y i - rows M X g i - P*d i
  have err (i : I) :
      |(r i:ℝ)| = (P:ℝ)*|(t + u g) i - d i| := by
    rw [← abs_of_pos hp', ← abs_mul]
    congr 1
    simp only [r,Int.cast_sub, Int.cast_mul, Pi.add_apply, t, u, Meq]
    field_simp
    ring
  refine ⟨fun j => (g j).val,d,r,fun j => ⟨Int.natCast_nonneg _,?_⟩,?_,?_,?_⟩
  · rw [← Mz]
    exact Int.ofNat_lt.mpr (ZMod.val_lt (g j))
  · intro i
    unfold r rows
    ring
  · simp_rw [err,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left total hp'.le
  · intro i
    rw [err,← mul_one_div]
    exact mul_le_mul_of_nonneg_left (each i) hp'.le


end OAI.NumberTheory.Transcendence.Tensor.Dual
