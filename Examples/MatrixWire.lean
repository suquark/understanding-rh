import Examples.MatrixExample
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- A worked example on integer restrictions of diagonal powers. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Example
open Matrix

/-- Diagonal of the n-fold power, indexed by ordered words. -/
abbrev Word (n : ℕ) := Fin n → Fin 3
def prodEntry {n : ℕ} (s : Fin 3 → ℕ) (w : Word n) := ∏ i, s (w i)
def copies {n : ℕ} (s : Fin 3 → ℕ) (r : ℕ) (w : Fin r × Word n) :=
  prodEntry s w.2

private def other (i : Fin 3) : Fin 3 := ![0,2,1] i
private def flipWord {n} (w : Word n) := fun i => other (w i)
private def count {n} (w : Word n) (j : Fin 3) : ℕ := ∑ i, if w i = j then 1 else 0

private theorem decompose {n} (s : Fin 3 → ℕ) (h : s 0 = 1) (w : Word n) :
    prodEntry s w = s 1 ^ count w 1 * s 2 ^ count w 2 := by
  have per (j : Fin 3) : s j =
      s 1 ^ (if j = 1 then 1 else 0 : ℕ) * s 2 ^ (if j = 2 then 1 else 0 : ℕ) := by
    fin_cases j <;> simp [h]
  unfold count prodEntry
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => per (w i)

private def slot {n} (w : Word n) : Fin 2 × Word n :=
  if count w 2 ≤ count w 1 then (0,w) else (1,flipWord w)

private def recover {n} (i : Fin 2 × Word n) : Word n :=
  if i.1 = 0 then i.2 else flipWord i.2

private theorem slot_inj {n} : Function.Injective (@slot n) := by
  apply Function.LeftInverse.injective (g := recover)
  intro w
  unfold slot
  split
  · simp [recover]
  · have h : ∀ i : Fin 3, other (other i) = i := by decide
    simp [recover]
    exact funext fun i => h (w i)

private def mult {n} (w : Word n) : ℕ :=
  if count w 2 ≤ count w 1 then 2^(count w 1-count w 2)
  else 6^(count w 2-count w 1)

private theorem payment {n} (w : Word n) :
    prodEntry u w = copies v 2 (slot w) * mult w := by
  have v1 := decompose v (by decide) w
  have v2 : prodEntry v (flipWord w) = 24^count w 1 * 2^count w 2 :=
    decompose (v ∘ other) (by decide) w
  have ut : prodEntry u w = 4^count w 1 * 12^count w 2 := decompose u (by decide) w
  rw [ut]
  unfold copies slot mult
  split
  · rename_i h
    change _ = prodEntry v w * _
    rw [v1]
    change _ = 2^count w 1 * 24^count w 2 * _
    generalize count w 1 = a, count w 2 = b at *
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add,pow_add, mul_right_comm _ (4^j),←mul_pow]
    rw [mul_right_comm _ (2^j) (24^b),←mul_pow,mul_assoc,←mul_pow]
    norm_num
  · rename_i h
    change _ = prodEntry v (flipWord w) * _
    rw [v2]
    generalize count w 1 = a, count w 2 = b at *
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [Nat.add_sub_cancel_left,pow_add,pow_add,←mul_assoc,←mul_pow,
      ←mul_assoc,←mul_pow,mul_assoc,←mul_pow]
    norm_num

/-- The shared bit selects the original or the exchanged word.
One side also multiplies its row by the integer ratio. -/
theorem one_bit_for_every_length (n : ℕ) :
    ∃ (P : Matrix (Word n) (Fin 2 × Word n) ℤ)
      (Q : Matrix (Fin 2 × Word n) (Word n) ℤ),
    P * form (copies v 2) * Q = form (prodEntry u) := by
  let P : Matrix (Word n) (Fin 2 × Word n) ℤ :=
    of (fun w i => if slot w = i then (mult w:ℤ) else 0)
  let Q : Matrix (Fin 2 × Word n) (Word n) ℤ :=
    of (fun i w => if slot w = i then 1 else 0)
  refine ⟨P,Q,?_⟩
  ext i j
  rw [Matrix.mul_apply]
  simp only [form, Matrix.mul_diagonal, P, Q, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [payment, mul_comm]
  · simp [h, Ne.symm h, slot_inj.eq_iff]

private theorem val_pos {n} {s : Fin 3 → ℕ} (h : ∀ i, s i ≠ 0) (w : Word n) :
    prodEntry s w ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => h (w i)

private theorem clear {n} :
    ∃ G : Matrix (Word n) (Word n) ℤ, form (prodEntry u) * G = (12:ℤ)^n • 1 := by
  let h (w : Word n) : ℤ := ∏ i, (![12,3,1] : Fin 3 → ℤ) (w i)
  refine ⟨Matrix.diagonal h, ?_⟩
  have mul' (i : Fin 3) : (u i:ℤ) * (![12,3,1] : Fin 3 → ℤ) i = 12 := by
    fin_cases i <;> decide
  unfold form
  rw [diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply,Matrix.one_apply,h,prodEntry,←Finset.prod_mul_distrib,mul']

/-- Clearing denominators in the inverse is impossible without an extra index. -/
theorem no_bitless {n : ℕ} (hn : 0 < n) (P Q : Matrix (Word n) (Word n) ℤ) :
    P * form (prodEntry v) * Q ≠ form (prodEntry u) := by
  intro he
  obtain ⟨G,hg⟩ := clear (n:=n)
  have hdet : (form (prodEntry u : Word n → ℕ)).det ≠ 0 := by
    rw [form,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Int.ofNat_ne_zero.mpr (val_pos upos i)
  rw [←he,Matrix.det_mul,Matrix.det_mul] at hdet
  have hP : P.det ≠ 0 := fun h => hdet (by rw [h,zero_mul,zero_mul])
  have h := congrArg (fun M => P.adjugate * M * P) ((congrArg (· * G) he).trans hg)
  rw [←Matrix.mul_assoc, ←Matrix.mul_assoc, ←Matrix.mul_assoc,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,Matrix.adjugate_mul,smul_comm (12^n:ℤ) P.det] at h
  let j : Word n := fun _ => 2
  have e := congrArg (fun M => M j j) h
  simp only [Matrix.smul_apply,smul_eq_mul] at e
  have k := mul_left_cancel₀ hP e
  rw [Matrix.mul_assoc,Matrix.mul_assoc,form,Matrix.diagonal_mul,
    prodEntry, show (∏ i, v (j i)) = 24^n by simp [v,j],Nat.cast_pow,
    Matrix.one_apply_eq,mul_one] at k
  have hd : (24:ℤ)^n ∣ (12:ℤ)^n := ⟨_, k.symm⟩
  exact (not_le_of_gt (pow_lt_pow_left₀ (by norm_num : (12:ℤ)<24) (by norm_num)
    hn.ne')) (Int.le_of_dvd (by positivity) hd)

private theorem rectangular {I J : Type} [Fintype I] [Fintype J] {K : Subfield ℂ}
    [NumberField K] (Z : Kit K) (d : Unified.Task K) (p : ↥d.primes)
    (x y : Grid) (A : Matrix I I ℤ) (Lft : Matrix J I ℤ) (Rgt : Matrix I J ℤ)
    (hn : coeff K A ≠ 0) (ho : coeff K (Lft*A*Rgt) ≠ 0) :
    ∀ᶠ u in demand Z, price d p x y (Lft*A*Rgt) u ≤ price d p x y A u := by
  let a := Survey.site x
  let b := Survey.site y
  let L := Layout.wire a b I
  let Ref := Layout.wire a b J
  let row (z : (I × I) × (J × J)) : K := Lft z.2.1 z.1.1
  let col (z : (I × I) × (J × J)) : K := Rgt z.1.2 z.2.2
  have hu : (L.prod Ref).Pure row := by
    apply Layout.At.pure (s:=a)
    intro i j h
    unfold row
    rw [h.1.1 rfl,h.2.1 rfl]
  have hv : (L.prod Ref).Pure col := by
    apply Layout.At.pure (s:=b)
    intro i j h
    unfold col
    rw [h.1.2 rfl,h.2.2 rfl]
  have small (z) : p.val.reading (row z * col z) ≤ 1 := by
    rw [←Int.cast_mul]
    exact p.val.int_le_one _
  have val (z : J × J) : coeff K (Lft*A*Rgt) z =
      ∑ i, coeff K A i * (row (i,z) * col (i,z)) := by
    simp only [coeff,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,row,col,Fintype.sum_prod_type,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have fixedPage {ι : Type} [Fintype ι] (T : ι × ι → K) :
      Obj.map snap (ticket (Layout.wire a b ι) T) = ticket (Layout.wire a b ι) T := by
    let L := Layout.wire a b ι
    have e : L.map snap = L := by
      simp only [L,Layout.wire,Layout.map_prod,Layout.map_atom,
        (show snap a = a from site_fixed x),(show snap b = b from site_fixed y)]
    change Obj.map snap (Raw.of L T).obj = (Raw.of L T).obj
    rw [←Raw.map_obj]
    change (Raw.of (L.map snap) T).obj = _
    rw [e]
  have h := hot Z d p ⟨∅,by simp [RationalSites],
    .kernel L Ref (coeff K A) (coeff K (Lft*A*Rgt)) hn ho _ (hu.mul hv) small val⟩
    (by simp only [hits,LocalTest.map,L,Ref,fixedPage])
  filter_upwards [h] with u h
  exact mul_le_mul_of_nonneg_left (sub_nonpos.mp h) d.rate_real.le

private abbrev fieldQ := (algebraMap ℚ ℂ).fieldRange
private def isoQ : ℚ ≃+* fieldQ := (algebraMap ℚ ℂ).rangeRestrictFieldEquiv
local instance nf0 : NumberField fieldQ := NumberField.of_ringEquiv ℚ fieldQ isoQ
local instance pb0 : PrimeBase fieldQ := PrimeBase.of_equiv isoQ

private def unitJob : Certified.RationalRead.Job where
  primes := {⟨2,Nat.prime_two⟩}
  cell := ⟨1,0,Fin.elim0,Fin.elim0,fun _ => 1,by decide⟩
  ok := by decide
  rate := 1
  rate_pos := by norm_num

private def unitPrice : Unified.Task fieldQ := unitJob.task isoQ

private def atTwo : ↥unitPrice.primes :=
  ⟨Certified.RationalRead.placeOf isoQ ⟨2,Nat.prime_two⟩,(unitJob.mem isoQ).mpr
    (Finset.mem_singleton_self _)⟩

private def basepoint : Grid := ![0,0]
private def endpoint : Grid := ![1,0]

private theorem standard : dist (Survey.site basepoint) (Survey.site endpoint) = 1 := by
  rw [EuclideanSpace.dist_eq]
  norm_num [Survey.site,Fin.sum_univ_two,basepoint,endpoint,Real.dist_eq]

private theorem price_mono {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [DecidableEq I] [DecidableEq J] (s : I → ℕ) (t : J → ℕ)
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (P : Matrix J I ℤ) (Q : Matrix I J ℤ) (h : P * form s * Q = form t) :
    phi 2 t 1 1 ≤ phi 2 s 1 1 := by
  by_contra! lt
  let ε := (phi 2 t 1 1 - phi 2 s 1 1)/3
  have he : 0 < ε := by unfold ε; linarith
  let Z := ShortFit.allowedKit fieldQ
  have pos := lt_of_lt_of_eq zero_lt_one standard.symm
  have src := matrix_price Z unitPrice atTwo basepoint endpoint (form s) s hs
    1 1 1 1 (by simp) (by simp) pos he
  have tgt := matrix_price Z unitPrice atTwo basepoint endpoint (form t) t ht
    1 1 1 1 (by simp) (by simp) pos he
  have nz : coeff fieldQ (form t) ≠ 0 := by
    rw [form_values]
    exact live (fun i => Nat.cast_ne_zero.mpr (ht i))
  have cmp := rectangular Z unitPrice atTwo basepoint endpoint (form s) P Q
    (by rw [form_values]; exact live (fun i => Nat.cast_ne_zero.mpr (hs i))) (h ▸ nz)
  rw [h] at cmp
  have hp : atTwo.val.resPrime.val = 2 := rfl
  have hr : unitPrice.rate = 1 := rfl
  have imp : ∀ᶠ row in demand Z, False := by
    filter_upwards [src,tgt,cmp] with row a b c
    rw [hp,hr,Rat.cast_one,standard,abs_lt] at a b
    unfold ε at a b
    linarith only [a.2,b.1,c,lt]
  obtain ⟨r,hr⟩ := ((above Z).mp imp).exists
  obtain ⟨val,hv⟩ := available r
  exact hr val hv

private def mass2 (a : ℕ) := exp (-((1:ℝ) * log (2:ℕ) * padicValNat 2 a) / 1)

private lemma log_mass {I : Type} [Fintype I] (s : I → ℕ) :
    phi 2 s 1 1 = log (∑ i, mass2 (s i)) := by
  unfold phi formula mass2
  rw [one_mul]

private lemma mult_mass {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mass2 (a*b) = mass2 a * mass2 b := by
  unfold mass2
  rw [padicValNat.mul ha hb,Nat.cast_add,mul_add,neg_add,add_div,exp_add]

private lemma prod_mass {n} (s : Fin 3 → ℕ) (hs : ∀ i, s i ≠ 0) (w : Word n) :
    mass2 (prodEntry s w) = ∏ i, mass2 (s (w i)) := by
  unfold prodEntry
  generalize (Finset.univ : Finset (Fin n)) = T
  induction T using Finset.induction_on with
  | empty => simp [mass2]
  | @insert i S h ih =>
    rw [Finset.prod_insert h,Finset.prod_insert h,
      mult_mass (hs _) (Finset.prod_ne_zero_iff.mpr (fun i _ => hs _)),ih]

private lemma power_mass {n} (s : Fin 3 → ℕ) (hs : ∀ i, s i ≠ 0) :
    (∑ w : Word n, mass2 (prodEntry s w)) = (∑ i, mass2 (s i)) ^ n := by
  simp only [prod_mass s hs]
  rw [←Fintype.prod_sum (κ := fun _ : Fin n => Fin 3) (fun _ i => mass2 (s i))]
  simp

private lemma evaluations :
    (∑ i, mass2 (v i)) = 13/8 ∧ (∑ i, mass2 (u i)) = 3/2 := by
  obtain ⟨a,b⟩ := values
  rw [log_mass] at a b
  have hp (s : Fin 3 → ℕ) : 0 < ∑ i, mass2 (s i) :=
    Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  exact ⟨(Real.log_injOn_pos (hp v) (by norm_num : 0 < (13:ℝ)/8)) a,
    (Real.log_injOn_pos (hp u) (by norm_num : 0 < (3:ℝ)/2)) b⟩

/-- In the opposite direction the cardinality of the common index
grows exponentially. The comparison uses the finite price tests at 2
with rate and distance both one, including the existence of a row. -/
theorem reverse_cost {n r : ℕ}
    (P : Matrix (Word n) (Fin r × Word n) ℤ)
    (Q : Matrix (Fin r × Word n) (Word n) ℤ)
    (h : P * form (copies u r) * Q = form (prodEntry v)) :
    (13/12:ℝ)^n ≤ r := by
  have hr : 0 < r := by
    by_contra! h0
    obtain rfl := Nat.eq_zero_of_le_zero h0
    let j : Word n := fun _ => 0
    have e := congrArg (fun M => M j j) h
    simp [Matrix.mul_apply,form,prodEntry,j,v] at e
  let : NeZero r := ⟨hr.ne'⟩
  have cmp := price_mono (copies u r) (prodEntry v)
    (fun j => val_pos upos j.2) (val_pos vpos) P Q h
  rw [log_mass,log_mass,power_mass v vpos,evaluations.1,Fintype.sum_prod_type] at cmp
  simp only [copies,power_mass u upos,evaluations.2,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at cmp
  rw [show (13:ℝ)/12 = (13/8)/(3/2) by norm_num,div_pow,div_le_iff₀ (by positivity)]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp cmp


end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Example
end
