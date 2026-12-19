module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Arithmetic.Basic

/-!
# Digit reductions

* The residue field is `ZMod P.q`.
* Reduction at one precision can be truncated to any earlier precision.
* Each new layer is an additive copy of the residue field by multiplication
  by the short lift of q^j.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma β_dvd_of_red_eq_zero {j} {x} (h : P.red j x = 0) : P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red] at h
  exact Ideal.mem_span_singleton.mp (P.cover_β j h)

/-! ### The residue field -/

@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]

@[simp] lemma res_α : P.res P.α = 0 := by rw [α, map_natCast, ZMod.natCast_self]

lemma ker_res : RingHom.ker P.res = RingHom.ker (P.red 1) := by
  unfold res
  rw [RingHom.ker_comp_of_injective _ (ZMod.ringEquivCongr (pow_one P.q)).injective]

lemma res_β {j : ℕ} (hj : P.h ≤ j) : P.res (P.β j) = 0 := by
  rw [← RingHom.mem_ker,P.ker_res]
  exact P.large_β j hj

/-! ### Truncation -/

/-- Truncation ring hom to any lower precision. -/
def trunc {j n : ℕ} (hj : j ≤ n) : ZMod (P.q ^ n) →+* ZMod (P.q ^ j) :=
  ZMod.castHom (pow_dvd_pow P.q hj) _

@[simp] lemma trunc_red {j n} (hj : j ≤ n) (x) :
    P.trunc hj (P.red n x) = P.red j x := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (P.red n x)
  have h : k - x ∈ RingHom.ker (P.red 1) ^ n := by
    rw [← P.ker_red, RingHom.mem_ker, map_sub, map_intCast, hk, sub_self]
  have hs : P.red j (k - x) = 0 := by
    rw [← RingHom.mem_ker, P.ker_red]
    exact Ideal.pow_le_pow_right hj h
  rw [map_sub, map_intCast] at hs
  rw [← hk, map_intCast]
  exact sub_eq_zero.mp hs

/-- The low product only has to agree at the precision of its digit. -/
lemma low_mul {j k : ℕ} (hk : k ≤ j) :
    P.red (j+1) (P.step (j-k) * P.α ^ k) = P.red (j+1) (P.step j) := by
  have h : P.step (j-k) - P.α ^ (j-k) ∈ RingHom.ker (P.red 1) ^ (j-k+1) := by
    rw [← P.ker_red, RingHom.mem_ker,map_sub,step,P.red_rep,α,map_pow,map_natCast,
      Nat.cast_pow, sub_self]
  have ha : P.α ^ k ∈ RingHom.ker (P.red 1) ^ k := by
    apply Ideal.pow_mem_pow
    rw [← P.ker_res, RingHom.mem_ker, P.res_α]
  have hv := Ideal.mul_mem_mul h ha
  rw [← pow_add, show j-k+1+k=j+1 by omega, sub_mul, ← pow_add,
    Nat.sub_add_cancel hk, ← P.ker_red, RingHom.mem_ker, map_sub, sub_eq_zero] at hv
  rw [hv, step, P.red_rep, α, map_pow, map_natCast, Nat.cast_pow]

/-! ### Layers -/

section Cyclic
variable {q : ℕ} [NeZero q]

/-- Remove the low j digits of the canonical representative. -/
def highDigit (j : ℕ) (y : ZMod (q ^ (j+1))) : ZMod q := ((y.val / q ^ j : ℕ) : ZMod q)

/-- Insert the digit a with all low digits zero. -/
def insertDigit (j : ℕ) (a : ZMod q) : ZMod (q ^ (j+1)) :=
  ((q ^ j * a.val : ℕ) : ZMod (q ^ (j+1)))

omit [NeZero q] in
lemma insert_nat (j n : ℕ) :
    insertDigit j (n : ZMod q) = ((q ^ j * n : ℕ) : ZMod (q ^ (j+1))) := by
  rw [insertDigit, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', pow_succ,
    Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

lemma high_insert (j : ℕ) (a : ZMod q) : highDigit j (insertDigit j a) = a := by
  have h : q ^ j * a.val < q ^ (j+1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (pow_pos (NeZero.pos _) _)
  rw [highDigit, insertDigit, ZMod.val_natCast, Nat.mod_eq_of_lt h,
    Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos q) _), ZMod.natCast_zmod_val]

lemma insert_add (j : ℕ) (a b : ZMod q) :
    insertDigit j (a + b) = insertDigit j a + insertDigit j b := by
  have e := insert_nat (q:=q) j (a.val + b.val)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_add, Nat.cast_add] at e
  exact e

omit [NeZero q] in
lemma insert_zero (j : ℕ) : insertDigit j (0 : ZMod q) = 0 := by
  simp [insertDigit]

omit [NeZero q] in
lemma trunc_insert {j : ℕ} (g : ZMod (q ^ (j+1)) →+* ZMod (q ^ j))
    (a : ZMod q) : g (insertDigit j a) = 0 := by
  rw [insertDigit, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- A single new digit in base q, with lower digits zero. -/
def layer (q j : ℕ) [NeZero q] : ZMod q →+ ZMod (q ^ (j+1)) :=
  ⟨⟨insertDigit j,insert_zero j⟩,insert_add j⟩

variable {j : ℕ} (g : ZMod (q ^ (j+1)) →+* ZMod (q ^ j))

lemma join_digit (x : ZMod (q ^ (j+1))) :
    ((g x).val : ZMod (q ^ (j+1))) + layer q j (highDigit j x) = x := by
  have e : g x = (x.val : ZMod (q ^ j)) := by rw [← map_natCast g,ZMod.natCast_zmod_val]
  change _ + insertDigit j _ = _
  rw [e,ZMod.val_natCast,highDigit,insert_nat,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

/-- One rule for shifting an individual letter and comparing two sums.
The low residues must agree. The shift is the difference of the top digits. -/
lemma layer_decode (x y : ZMod (q ^ (j+1))) (a : ZMod q) :
    x + layer q j a = y ↔ g y = g x ∧ a = highDigit j y - highDigit j x := by
  have diff (e : g y = g x) : layer q j (highDigit j y - highDigit j x) = y - x := by
    have hy := join_digit g y
    rw [e] at hy
    rw [map_sub]
    rw [← add_sub_add_left_eq_sub _ _ ((g x).val : ZMod (q ^ (j+1))),hy,join_digit g x]
  rw [add_comm x,← eq_sub_iff_add_eq]
  constructor
  · intro h
    have e : g y = g x := sub_eq_zero.mp (by rw [← map_sub,← h]; exact trunc_insert g a)
    exact ⟨e,(show Function.LeftInverse (highDigit j) (layer q j) from high_insert j).injective
      (h.trans (diff e).symm)⟩
  · rintro ⟨e,rfl⟩
    exact diff e

end Cyclic

lemma layer_res (j x) : layer P.q j (P.res x) = P.red (j+1) (P.step j * x) := by
  let y := P.red (j+1) x
  let g : ZMod (P.q ^ (j+1)) →+* ZMod P.q :=
    (ZMod.ringEquivCongr (pow_one P.q)).toRingHom.comp
      (P.trunc (show 1 ≤ j + 1 by omega))
  have e : g y = P.res x := by
    rw [show g y = _ from RingHom.comp_apply _ _ y]
    simp [y, res]
  have he : (y.val : ZMod P.q) = P.res x := by
    rw [← map_natCast g, ZMod.natCast_zmod_val, e]
  change insertDigit j (P.res x) = _
  rw [← he, insert_nat, Nat.cast_mul, ZMod.natCast_zmod_val, map_mul,step,P.red_rep]

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
