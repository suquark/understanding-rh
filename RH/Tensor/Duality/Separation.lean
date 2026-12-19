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

/-- The short dual test gives simultaneous approximations on one finite grid.
Only the number of group elements matters for amplification. -/
public theorem finite_mesh (X : J → I → ℤ) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (card : (D*Q).toNat ^ Fintype.card J ≤ 2^k)
    (B : ℝ) (hgap : (Fintype.card I : ℝ) * ((m:ℝ)*k*B) < D * (Q:ℝ))
    (small : ∀ j i, |(X j i:ℝ)| ≤ B)
    (test : ∀ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ (m:ℝ)*k) →
      (∀ j, f ⬝ᵥ X j = 0) → f ⬝ᵥ Y = 0) :
    ∃ (c : J → ℤ) (d : I → ℤ), (∀ j, 0 ≤ c j ∧ c j < D*Q) ∧
      ∀ i, |(Y i : ℝ) - ((∑ j, c j * X j i : ℤ):ℝ) / D - Q * d i| ≤ Q/(m:ℝ) := by
  classical
  let M := (D*Q).toNat
  have Mz : (M:ℤ) = D*Q := Int.toNat_of_nonneg (mul_pos hD hQ).le
  have Mpos : 0 < M := by exact_mod_cast (show 0 < (M:ℤ) by rw [Mz]; exact mul_pos hD hQ)
  let _ : NeZero M := ⟨Mpos.ne'⟩
  have Meq : (M:ℝ) = (D:ℝ)*Q := by exact_mod_cast Mz
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let u (g : J → ZMod M) (i : I) := -(rows M X g i : ℝ) / M
  let t (i : I) := (Y i : ℝ) / Q
  have hu (f : I → ℤ) (g h : J → ZMod M) :
      phase (angle f (u (g+h))) = phase (angle f (u g)) * phase (angle f (u h)) := by
    simp only [u, wave_pair]
    have e := wave_congr (dot_mod M f (x := rows M X (g+h))
      (y := rows M X g + rows M X h) (rows_add X g h))
    rwa [dotProduct_add, wave_add] at e
  have ht (f : I → ℤ) (short : ∀ i, |(f i:ℝ)| ≤ (m:ℝ)*k)
      (triv : ∀ g, phase (angle f (u g)) = 1) : phase (angle f t) = 1 := by
    have kill (j : J) : f ⬝ᵥ X j = 0 := by
      apply wave_zero (M := M)
      · have e := triv (Pi.single j 1)
        simp only [u, wave_pair] at e
        exact (wave_congr (dot_mod M f (x := rows M X (Pi.single j 1))
          (y := X j) (rows_single X j))).symm.trans e
      · simp only [dotProduct,Int.cast_sum,Int.cast_mul]
        calc
          _ ≤ ∑ _ : I, ((m:ℝ)*k)*B := by
            refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (short i) (small j i) (abs_nonneg _) (by positivity)
          _ < _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Meq]
            exact hgap
    have pair := test f short kill
    have e : angle f t = ((f ⬝ᵥ Y:ℤ):ℝ)/Q := by
      simp only [angle, t, dotProduct, Int.cast_sum, Int.cast_mul, mul_div_assoc', Finset.sum_div]
    rw [e,pair,Int.cast_zero,zero_div,phase_zero]
  have sz : Fintype.card (J → ZMod M) ≤ 2^k := by
    rw [Fintype.card_fun, ZMod.card]
    exact card
  obtain ⟨g,hg⟩ := MeshFourier.close u t m k hm hk sz (by ext i; simp [u,rows]) hu ht
  choose d hd using hg
  refine ⟨fun j => (g j).val,d,fun j => ⟨Int.natCast_nonneg _,?_⟩, fun i => ?_⟩
  · rw [← Mz]
    exact Int.ofNat_lt.mpr (ZMod.val_lt (g j))
  · have h := mul_le_mul_of_nonneg_left (hd i) Qpos.le
    rw [← abs_of_pos Qpos, ← abs_mul, abs_of_pos Qpos] at h
    change |(Y i : ℝ) - (rows M X g i : ℝ) / D - Q * d i| ≤ _
    convert h using 1
    · unfold u t
      rw [Meq]
      congr 1
      field_simp
      ring
    · field_simp

end OAI.NumberTheory.Transcendence.Tensor.Dual
