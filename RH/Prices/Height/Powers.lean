module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Span
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Retract
public import RH.Prices.Height.Signs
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

theorem bits_ceiling (T : Type) [Fintype T] [Nonempty T] :
    bits T ≤ ↑(Nat.clog 2 (Fintype.card T)) := by
  rw [bits_le_iff, Real.rpow_natCast]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card T)

def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)

private theorem fits_act_finite {place : Row K} (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound (Sum.inl place) v a) : LocalBound (Sum.inl place) (act d v) a := by
  intro y
  refine RowBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (RowBound.of_int _ (isIntegral_intCast (B:=K) (d (x, y))))

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}

/-- The same finite indices serve all places. Preserve the coordinates
until the last step so that the signs act on the actual rows. -/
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

/-- The unique base-field coordinate of an entry. Over the rational
numbers this map is the identity. -/
def Rows.read (F : Type) [Field F] [Rows F] [CharZero F] : F →+* ℚ :=
  let : Arith.PrimeBase F := Rows.rational
  (RingEquiv.ofBijective (algebraMap ℚ F)
    ⟨(algebraMap ℚ F).injective,Arith.PrimeBase.onto⟩).symm.toRingHom

def Columns.stack (C : Columns K X) (i : C.I) (x : X) : ℚ :=
  Rows.read K (C.row (.inr ()) i x)

private lemma read_norm (x : K) :
    ‖Rows.arch K x‖ ^ 2 = ((Rows.read K x : ℚ) : ℝ) ^ 2 := by
  change ‖((Rows.read K x : ℚ) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_ratCast,sq_abs]

private lemma read_cost (C : Columns K X) (i : C.I) (d : X × Y → ℤ)
    (h : ∑ y, (∑ x, C.stack i x * d (x,y)) ^ 2 ≤
      ↑(Fintype.card Y) * (Fintype.card C.I : ℚ) * ∑ x, C.stack i x ^ 2) :
    ∑ y, ‖Rows.arch K (act d (C.row (.inr ()) i) y)‖ ^ 2 ≤
      ↑(Fintype.card Y) * (Fintype.card C.I : ℝ) * ∑ x, ‖Rows.arch K (C.row (.inr ()) i x)‖ ^ 2 := by
  have cast := (Rat.cast_le (K:=ℝ)).mpr h
  unfold Columns.stack at cast
  push_cast at cast
  simp only [read_norm]
  simp only [act,map_sum,map_mul,map_intCast]
  push_cast
  exact cast

def restrictionDegree [Fintype S] (L : Layout S X) (M : Layout S Y) : ℕ :=
  maskDegree (L.prod M) + (∑ s : S, legRate L s)

/-- Each leaf supplies one integral array and either one row or a binary
split at each place. The last two indices bound the polynomial degree of
the number of terms and the height. All powers come from this finite tree. -/
inductive Basis :
    {X : Type} → [Fintype X] → Layout S X → (X → K) → ℕ → ℝ → Type 1 where
  | plain {X : Type} [Fintype X] {L : Layout S X} {v : X → K}
      {a : ℝ} (hv : IntegralEntries v) (u : LocalIndex K → ℝ) (hu : tax u ≤ a)
      (loc : ∀ t, LocalBound t v (u t)) : Basis L v 0 a
  | two {X : Type} [Fintype X] {L : Layout S X} {v : X → K} {a : ℝ}
      (hv : IntegralEntries v) (u : LocalIndex K → ℝ) (hu : tax u ≤ a)
      (w : LocalIndex K → Bool → X → K) (j : LocalIndex K → Bool → ℤ)
      (sum : ∀ t, v = ∑ i, w t i)
      (ok : ∀ t i, LocalBound t (w t i) (u t - 1 + j t i)) :
      Basis L v 1 a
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
Testing it uses just the two arrays, before any signs or places are read. -/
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

/-- Use the same selected signs at every place. Each covering column
needs its local rows only at the power being tested. -/
theorem explicit_restriction [Fintype S] [Nonempty X] {d m : ℕ} {e : ℝ}
    {V : WeightTest K S} (C : Columns K (Fin m → X)) (hit : covers L v M z m)
    (transfer : ∀ t i (a : SignIndex L M m),
      let d := selectedSign L M m C.stack a
      let y := (Raw.of (M.pow m) (act (kernel L M m d) (C.row t i))).obj
      y ≠ 0 → V t y (C.grade t i))
    (g : C.Valid (tpow v m) a (charge d m))
    (pass : charge (max d (restrictionDegree L M)) m ≤ e) :
    SpanBound (M.pow m) (tpow z m) (a+e) e V := by
  let b := charge d m
  have mono (r f : ℕ) (le : r ≤ f) : charge r m ≤ charge f m :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (bits_nonneg _)
  have small : b ≤ e := (mono d _ (le_max_left _ (restrictionDegree L M))).trans pass
  have big := (mono _ _ (le_max_right d (restrictionDegree L M))).trans pass
  obtain ⟨hv,hi,u,hu,eq,g⟩ := g
  let B := SignIndex L M m
  let p := selectedSign L M m C.stack
  obtain ⟨span,cost⟩ := benign_explicit K L M m C.stack
  obtain ⟨r,hz⟩ := hit
  obtain ⟨c,ec⟩ := span r
  let extra := bits (Fin m → Y) + b
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (charge_nonneg ..)
  have cost' : ↑(Fintype.card (Fin m → Y)) * (Fintype.card C.I : ℝ) ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul (card_le_rpow_bits _) hi (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  have size : (Fintype.card B : ℝ) ≤ (2:ℝ)^e := by
    apply le_trans _ (two_mono big)
    rw [two_charge, restrictionDegree]
    exact_mod_cast benign_power L M m
  let D i := kernel L M m (p i)
  refine ⟨B,inferInstance,size,c,(fun i => act (D i) (tpow v m)),?_,fun i => ?_⟩
  · intro y
    simp_rw [hz,ec,act,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra
    linarith only [hu,small]
  refine ⟨C.I, C.size, hi.trans (two_mono small),
    (fun k => act (D i) (C.row t k)), C.grade t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | inl place => exact (fits_act_finite _ (g _ k)).mono (le_add_of_nonneg_left he)
    | inr σ =>
      cases σ
      simp only [LocalBound,two_add extra,mul_pow]
      exact (read_cost C k (D i) (cost i k)).trans
        (mul_le_mul cost' (show ∑ x, ‖Rows.arch K (C.row (Sum.inr ()) k x)‖ ^ 2 ≤ _ from (g (Sum.inr ()) k))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  · exact transfer t k i hn

end PowerBound

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
