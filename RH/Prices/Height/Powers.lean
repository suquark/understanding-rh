module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Span
public import RH.Prices.Height.GradedSums
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract
public import RH.Prices.Height.Masks
import Mathlib.Data.Nat.Log

/-!
# Span bounds for restrictions of tensor powers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Rows K] [Fintype X] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n+1))

theorem charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)

theorem charge_add (d e n) :
    charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge (d n) :
    (2:ℝ) ^ charge d n = ↑(n+1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]

/-- One rational archimedean coordinate requires no embedding factor. -/
theorem charge_test {k : ℕ} (hk : 0 < k) (d ℓ n : ℕ) :
    (n+1)^(d*k) ≤ 2^(ℓ*n) ↔ charge d n ≤ (ℓ:ℝ) * (1 / k) * n := by
  have eq : (ℓ:ℝ) * (1 / k) * n = ↑(ℓ*n) / (k:ℝ) := by
    push_cast
    ring
  rw [eq, le_div_iff₀ (by positivity : (0:ℝ) < k),
    ← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),
    Real.rpow_mul_natCast (by norm_num), two_charge, Real.rpow_natCast,pow_mul]
  norm_cast

def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)

private theorem fits_act_finite {place : Row K} (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound (Sum.inl place) v a) : LocalBound (Sum.inl place) (act d v) a := by
  intro y
  refine RowBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (RowBound.of_int _ (isIntegral_intCast (B:=K) (d (x, y))))

omit [Fintype Y] in
/-- Each output coordinate of a zero-one image sums a subset of the input.
This estimate is independent of the number of coordinates and of the row. -/
theorem act_binary_entry (d : X × Y → ℤ) (binary : ∀ z, d z = 0 ∨ d z = 1)
    (v : X → K) (y : Y) :
    ‖Rows.arch K (act d v y)‖ ≤ ∑ x, ‖Rows.arch K (v x)‖ := by
  rw [act, map_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
  rcases binary (x,y) with h | h <;> simp [h]

/-- Summing the coordinate estimate costs the size of the output format once. -/
theorem fits_act_ordinary (d : X × Y → ℤ) (binary : ∀ z, d z = 0 ∨ d z = 1)
    {v : X → K} {a : ℝ} (h : LocalBound (.inr ()) v a) :
    LocalBound (.inr ()) (act d v) (bits Y + a) := by
  simp only [LocalBound] at h ⊢
  refine (Finset.sum_le_sum (fun y _ => (act_binary_entry d binary v y).trans h)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, two_add]
  exact mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity)

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}

/-- The same finite indices serve all places. -/
structure Columns (K X : Type) [Field K] [Rows K] where
  I : Type
  [size : Fintype I]
  row : LocalIndex K → I → X → K
  grade : LocalIndex K → I → ℤ

attribute [instance] Columns.size

def Columns.obj (C : Columns K X) (L : Layout S X) (t : LocalIndex K) (i : C.I) :=
  (Raw.of L (C.row t i)).obj

def Columns.Valid (C : Columns K X) (v : X → K) (a b : ℝ) : Prop :=
  IntegralEntries v ∧ (Fintype.card C.I : ℝ) ≤ 2^b ∧
  ∃ u : LocalIndex K → ℝ, tax u ≤ a ∧
    (∀ t x, v x = ∑ i, C.row t i x) ∧
    ∀ t i, LocalBound t (C.row t i) (u t + C.grade t i)

def restrictionDegree (L : Layout S X) (M : Layout S Y) : ℕ :=
  maskDegree (L.prod M)

/-- Each leaf supplies one integral array and a finite sum at
each place with one exponent per summand. The last two indices bound the polynomial degree of
the number of terms and the height. All powers come from this finite tree. -/
inductive Basis :
    {X : Type} → [Fintype X] → Layout S X → (X → K) → ℕ → ℝ → Type 1 where
  | plain {X : Type} [Fintype X] {L : Layout S X} {v : X → K}
      {a : ℝ} (hv : IntegralEntries v) (u : LocalIndex K → ℝ) (hu : tax u ≤ a)
      (loc : ∀ t, LocalBound t v (u t)) : Basis L v 0 a
  | graded {X : Type} [Fintype X] {L : Layout S X} {v : X → K} {a : ℝ}
      (hv : IntegralEntries v) (u : LocalIndex K → ℝ) (hu : tax u ≤ a)
      (w : LocalIndex K → GradedSum K X) (sum : ∀ t, (w t).value = v)
      (ok : ∀ t, (w t).Fits t (u t)) :
      Basis L v (2 * Finset.univ.sup fun t => (w t).limit) a
  | raise {X : Type} [Fintype X] {L : Layout S X} {v : X → K} {d : ℕ}
      {a a' : ℝ} (t : Basis L v d a) (ha : a ≤ a') : Basis L v d a'
  | pair {X Y : Type} [Fintype X] [Fintype Y] {L : Layout S X} {M : Layout S Y}
      {v : X → K} {z : Y → K} {c d : ℕ} {a a' : ℝ}
      (left : Basis L v c a) (right : Basis M z d a') :
      Basis (L.prod M) (tmul v z) (c+d) (a+a')
  | copies {X : Type} [Fintype X] {L : Layout S X} {v : X → K}
      {d : ℕ} {a : ℝ} (t : Basis L v d a) (m : ℕ) (hm : 0 < m) :
      Basis (L.pow m) (tpow v m) (Nat.clog 2 (m+1)*d) (m*a)

namespace PowerBound

variable {a : ℝ}

/-- A linear system with one unknown for each local count class.
Testing it uses just the two arrays, independently of the place. -/
def covers (L : Layout S X) (v : X → K) (M : Layout S Y) (z : Y → K) (m : ℕ) : Prop :=
  ∃ r : Counts (L.prod M) m → K, ∀ y, tpow z m y =
    ∑ x, tpow v m x * ∑ b, r b * countMask (L.prod M) m b (fun j => (x j,y j))

omit [NumberField K] [Rows K] in
/-- A restriction guarantees solvability. Its coefficients need not be found. -/
theorem covers_of_res (res : L.Res v M z) (m : ℕ) : covers L v M z m := by
  obtain ⟨f,hf,hz⟩ := (Layout.res_iff _ _ _ _).mp res
  obtain ⟨r,eq⟩ := (local_masks (L.prod M) m).2.2.2 K f hf
  refine ⟨r,fun y => ?_⟩
  rw [tpow_apply]
  simp_rw [hz,Fintype.prod_sum,Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun x _ =>
    congrArg (tpow v m x * ·) (eq (fun j => (x j,y j)))

/-- Use the actual binary kernels from the covering system at all places.
At the ordinary place charge only for the number of output coordinates. -/
theorem explicit_restriction {d m : ℕ} {e : ℝ}
    {V : WeightTest K S} (C : Columns K (Fin m → X)) (hit : covers L v M z m)
    (transfer : ∀ t i (b : Counts (L.prod M) m),
      let y := (Raw.of (M.pow m) (act (kernel L M m b) (C.row t i))).obj
      y ≠ 0 → V t y (C.grade t i))
    (g : C.Valid (tpow v m) a (charge d m))
    (pass : charge (max d (restrictionDegree L M)) m ≤ e) :
    SpanBound (M.pow m) (tpow z m) a e V := by
  have mono (r f : ℕ) (le : r ≤ f) : charge r m ≤ charge f m :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (bits_nonneg _)
  have small := (mono d _ (le_max_left _ (restrictionDegree L M))).trans pass
  have big := (mono _ _ (le_max_right d (restrictionDegree L M))).trans pass
  obtain ⟨hv,hi,u,hu,eq,g⟩ := g
  obtain ⟨r,hz⟩ := hit
  let B := Counts (L.prod M) m
  let D := kernel L M m
  let extra := bits (Fin m → Y)
  have size : (Fintype.card B : ℝ) ≤ (2:ℝ)^e := by
    apply le_trans _ (two_mono big)
    rw [two_charge, restrictionDegree]
    exact_mod_cast (local_masks (L.prod M) m).1
  refine ⟨B,inferInstance,size,r,(fun i => act (D i) (tpow v m)),?_,fun i => ?_⟩
  · intro y
    simp_rw [hz,act,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    rw [add_comm extra]
    exact add_le_add_left hu _
  refine ⟨C.I, C.size, hi.trans (two_mono small),
    (fun k => act (D i) (C.row t k)), C.grade t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | inl place => exact (fits_act_finite _ (g _ k)).mono (le_add_of_nonneg_left (bits_nonneg _))
    | inr σ => exact fits_act_ordinary _ (kernel_binary m i) (g _ k)
  · exact transfer t k i hn

end PowerBound

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
