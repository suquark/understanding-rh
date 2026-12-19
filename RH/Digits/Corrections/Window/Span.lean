module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Window.Credit
public import RH.Digits.Corrections.Window.Counting
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Multiset.Sort

/-!
# Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. The integer functions below assign the slots before the choice
of any matrices or real thresholds. The proof verifies their coefficient
bounds at the same time as their effect modulo the subgroup.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

/-! The sign of a slot assignment records the number of pads.
In a terminal assignment with at least m pads we distinguish
the most recently assigned one. -/
namespace Weights
variable {B : ℕ}

def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)

def unit (e : Term B) : Term B → ℤ := fun x => if x = e then 1 else 0

def batch (B m : ℕ) : Multiset (Fin B) := (2 * m) • Finset.univ.val

def record (m r j : ℕ) (extra : Bool) (l : Multiset (Fin B)) (p : List (Fin B)) :
    Term B → ℤ :=
  if m ≤ p.length then
    match p with
    | [] => 0
    | i :: rest => unit ⟨slots r l rest, i, j, extra⟩
  else 0

def place (m r j : ℕ) (extra : Bool) :
    List (Fin B) → Multiset (Fin B) → List (Fin B) → Term B → ℤ
  | [], l, p => record m r j extra l p
  | i :: rest, l, p =>
    place m r j extra rest (i ::ₘ l) p - place m r j extra rest l (i :: p)

def high (m i j : ℕ) (extra : Bool) : Term B → ℤ :=
  if 2*m*B ≤ i then place m (i - 2*m*B) j extra (batch B m).sort 0 [] else 0

/-- The product rule puts each remaining bit in the window or the fast factor. -/
def expand (m : ℕ) (extra : Bool) : ℕ → ℕ → ℕ → Term B → ℤ
  | 0, i, j => high m i j extra
  | n+1, i, j => expand m extra n (i+1) j + expand m extra n i (j+1)

def upper (m : ℕ) (extra : Bool) (n : ℕ) : Term B → ℤ :=
  expand m extra n 0 0

end Weights

noncomputable section
open Weights

open Series

/-- Parameters for the spanning proof. `d := 2 * m * B` slots will be assigned. -/
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  mem_terms (e) : e ∈ balancedTable m k B ↔ Term.Bounds m k e ∧ Balanced m e

namespace Series

variable {α R : Type*} [Ring R]

theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]

end Series

namespace Problem

variable {C : Type u} (q : Problem C)

/-- Number of slots to assign. -/
def d : ℕ := 2 * q.m * q.B

theorem k_eq : q.k = 2 * q.d := q.hk'

variable [Fintype C] [DecidableEq C]

/-- One window test for this problem, including the coefficient ring. -/
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p

attribute [instance] Test.ring

/-- A matrix for each test. -/
abbrev Family := (x : q.Test) → Matrix C C x.R

/-- The error subgroup consists of matrices with full credit, plus matrices of slow
displacement (both of bounded degree). -/
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))

/-- A family has a representation by correction terms at a given log cost. -/
def Good (n : ℕ) (f : q.Family) (c : Term q.B → ℤ) : Prop :=
  (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ balancedTable q.m q.k q.B, c e • e.eval q.t q.a q.b x.T ∈ q.err x

variable {q}
variable {f g : q.Family} {n : ℕ} {c w : Term q.B → ℤ}

theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute l k

theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f 0 :=
  ⟨by simp, fun x => by simpa using hf x⟩

theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e ∧ Balanced q.m e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f (Weights.unit e) := by
  unfold Weights.unit
  constructor
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]

theorem Good.mono (hf : q.Good n f c) {n' : ℕ} (h : n ≤ n') : q.Good n' f c := by
  obtain ⟨hc, hcf⟩ := hf
  exact ⟨fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩

theorem Good.congr (hf : q.Good n f c) (h : ∀ x, f x = g x) : q.Good n g c := by
  rwa [← funext h]

theorem Good.neg (hf : q.Good n f c) : q.Good n (-f) (-c) := by
  obtain ⟨hc, hcf⟩ := hf
  refine ⟨by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)

theorem Good.add (hf : q.Good n f c) (hg : q.Good n g w) : q.Good (n + 1) (f + g) (c + w) := by
  obtain ⟨hc, hcf⟩ := hf
  obtain ⟨hd, hdg⟩ := hg
  refine ⟨fun e => ?_, ?_⟩
  · rw [Pi.add_apply,pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)

theorem Good.sub (hf : q.Good n f c) (hg : q.Good n g w) : q.Good (n + 1) (f - g) (c - w) := by
  rw [sub_eq_add_neg,sub_eq_add_neg c w]
  exact hf.add hg.neg

/-! ## Slot assignments -/

section

variable {B : ℕ}

variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)

private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]

private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]

private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]

private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]

end

variable (q)

/-- Assign `2*m` slots to every chunk. -/
private abbrev batch : Multiset (Fin q.B) := Weights.batch q.B q.m

omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, Weights.batch, d, Multiset.card_nsmul]

omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Weights.batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]

/-- Optional extra bit. -/
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1

/-- The basic expression with a window coefficient. -/
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x

private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]

omit [Fintype C] [DecidableEq C] in
private theorem assigned (r : ℕ) (i : Fin q.B) (l p : Multiset (Fin q.B)) (j : ℕ)
    (extra : Bool) (h : l + (i ::ₘ p) = q.batch) :
    Balanced q.m ⟨slots r l p, i, j, extra⟩ := by
  intro a
  have low (n : ℕ) (x y : Multiset (Fin q.B)) : (slots n x y).count (.low a) = x.count a := by
    induction n with
    | zero =>
      induction x using Multiset.induction_on with
      | empty =>
        induction y using Multiset.induction_on with
        | empty => simp [slots]
        | cons u s ih => rw [slots_pad, Multiset.count_cons, ih]; simp
      | cons u s ih => rw [slots_low,Multiset.count_cons, ih,Multiset.count_cons]; simp
    | succ n ih => rw [slots_bit,Multiset.count_cons, ih];simp
  have pad (n : ℕ) (x y : Multiset (Fin q.B)) : (slots n x y).count (.pad a) = y.count a := by
    induction n with
    | zero =>
      induction x using Multiset.induction_on with
      | empty =>
        induction y using Multiset.induction_on with
        | empty => simp [slots]
        | cons u s ih => rw [slots_pad,Multiset.count_cons,ih,Multiset.count_cons];simp
      | cons u s ih => rw [slots_low,Multiset.count_cons, ih];simp
    | succ n ih => rw [slots_bit,Multiset.count_cons, ih];simp
  have e := count_batch q a
  rw [← h,Multiset.count_add,Multiset.count_cons] at e
  dsimp only
  rw [low,pad,add_assoc]
  simpa [eq_comm,add_comm,add_assoc,add_left_comm] using e

private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l : Multiset (Fin q.B)) (p : List (Fin q.B)) (h : l + ↑p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) (record q.m r j extra l p) := by
  have hcard : l.card + (↑p : Multiset (Fin q.B)).card = q.d := by rw [← Multiset.card_add, h, card_batch]
  unfold record
  by_cases hp : q.m ≤ p.length
  · -- Correction case. We can mark a pad, and low cost is at most d - m.
    simp only [hp, ↓reduceIte]
    have pos := q.hm.trans_le hp
    obtain _ | ⟨i,p⟩ := p
    · simp at pos
    simp only [← Multiset.cons_coe] at h hcard ⊢
    rw [← Multiset.coe_card, ← Multiset.cons_coe] at hp
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · refine ⟨?_, assigned q r i l p j extra h⟩
      rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  · -- Kept terms have many lows for every chunk, so have full credit.
    simp only [hp, ↓reduceIte]
    rw [← Multiset.coe_card] at hp
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := (↑p : Multiset (Fin q.B)).count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))

private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo : List (Fin q.B)) (l : Multiset (Fin q.B)) (p : List (Fin q.B))
    (h : ↑todo + (l + ↑p) = q.batch) :
    q.Good todo.length (q.block (slots (r + todo.length) l p) j extra)
      (place q.m r j extra todo l p) := by
  induction todo generalizing l p with
  | nil =>
    rw [Multiset.coe_nil,zero_add] at h
    rw [List.length_nil, Nat.add_zero, place]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [place, List.length_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [← Multiset.cons_coe,Multiset.cons_add] at h
    apply Good.sub
    · exact ih _ _ (by simpa using h)
    · exact ih _ (i :: p) (by rw [← Multiset.cons_coe,Multiset.add_cons,Multiset.add_cons];exact h)

private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j + 1) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) (high q.m i j extra) := by
  unfold high
  change q.Good q.d _ (if q.d ≤ i then place q.m (i-q.d) j extra q.batch.sort 0 [] else 0)
  by_cases hi : q.d ≤ i
  · -- Enough window slots for all the assignments.
    simp only [hi, ↓reduceIte]
    have eq : i - q.d + q.d = i := Nat.sub_add_cancel hi
    have act := assign q (i-q.d) j extra (by omega) q.batch.sort 0 [] (by simp)
    rw [Multiset.length_sort, card_batch, eq] at act
    simpa [slots] using act
  · -- Too many slots above speed b, so this term vanishes.
    simp only [hi, ↓reduceIte]
    rw [q.k_eq] at h
    have hj : q.d ≤ j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by have := q.hk; have := q.k_eq; omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _

/-! ## Representability of the fast coefficients -/

/-- Split slots in the identity `U_a = W * U_b` (`U` denotes `fast`).
Assign `i` to the window, `j` to `U_b`, with `n` more slots. -/
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n + 1) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) (fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x) (expand q.m extra n i j) := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    rw [expand]
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Fast coefficients of relevant degrees can be represented by the correction terms,
with or without a trailing bit. -/
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n + 1) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) (fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x) (upper q.m extra n) := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast,upper] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost

end Problem
end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
