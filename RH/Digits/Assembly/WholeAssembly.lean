import RH.Digits.Assembly.WholeSum
import RH.Digits.Assembly.WholeGoal
import RH.Digits.Assembly.WholeLift
import RH.Digits.Depth.WholeDepth
import RH.Digits.Increments.WholeEndpointGain
import RH.Digits.Assembly.WholeUpperMargin
import RH.Digits.Assembly.WholeRead

/-!
The assignment contains one independent split per position. At each step
we price a single bit at the axis, with the carry determined by the prefix.
The prefix retains exactly the bits already recorded. Both bounds
use the same physical split.
-/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Primes PriceDescent.Window
open Filter Certified Certified.Watch NumberField Thermal.Witness Unified.Observation
open scoped Classical

namespace UniformDigits.Whole
open BinaryCompute (Params Index atPosition)
open UniformPrice (c R)
open OnePeriod (block)
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
    {Z : Kit K} {j₀ : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2}

theorem start_free (v : Params) (n : ℕ) (J : Ice G (ZMod 2)) :
    ∀ᶠ t in G, J.center (history v n v.m) t = 0 := by
  have empty : history v n v.m = View.copies ∅ (id : Assign v n → _) := by
    rw [history]
    apply View.ext
    intro s a b
    refine ⟨fun _ h => (Finset.notMem_empty s h).elim, fun _ => ⟨fun k => ?_,fun _ => ?_⟩⟩
    · have he := not_lt.mpr (Finset.mem_Ico.mp k.property).1
      change (atFull v n k).rel s (cut v n v.m a k) (cut v n v.m b k)
      rw [cut,cut,ite_eq_right he,ite_eq_right he]
    · funext k
      simp only [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp k.property).1)]
  rw [empty]
  simpa only [Cell.hull_empty, Cell.width_zero, zero_mul] using
    J.center_copies_width (Assign v n) ∅

set_option maxRecDepth 4000
set_option exponentiation.threshold 512

/-- Carry and current position are separate factors. The right endpoint
holds the bit subtracted from the carry and the selected parity. -/
theorem step (v : Params) (P : Paired Z j₀ ρ G) (i : Index v)
    {ε : ℝ} (he : 0 < ε) :
    let n := block v
    ∀ᶠ u in G, Paid.liftCost P v n i u + n * c / 2 ≤
      P.sheet.center (history v n (i.val+1)) u - P.sheet.center (history v n i.val) u +
        n / R v.N v.P i.val + ε := by
  intro n
  let d := atPosition v i
  let _ : Nonempty (Weight.Table.Raw d n) := ⟨Weight.Table.rawZero d n⟩
  have h : (Weight.Table.rawMore d n).comap Prod.fst ≤ (atFull v n i).center :=
    fun _ _ _ h => h.1.1
  have high := (Paid.high d n).pull_center (W:=atFull v n i) (f:=Prod.fst) h
  have hn : (d.B:ℝ)^200 ≤ (splitHeight v:ℝ) := by
    have h₀ := (pow_le_pow_right₀ (BinaryConvex.base_one d.B d.precision_min) (by decide : 200 ≤ 6000)).trans
       (BinaryCompute.height_le d)
    rw [splitHeight,Nat.cast_pow]
    exact h₀
  have cert := Endpoint.cert_pull (W:=atFull v n i) (g:=Prod.fst)
    (raw_more_cert d n (splitHeight v) hn) h
  have pay := Endpoint.at_one (V:=atFull v n i) (n:=n)
    (Y:=fun e => e.1.1.Y) (b:=fun e => e.1.1.b)
    (z:=fun e => BinaryPrice.bit (o v n i) e.1) (history v n i.val) (carry v n i.val)
    (splitHeight v) (J:=P.sheet) (L:=Paid.liftCost P v n i) d.precision_min
    high (BinaryCompute.height_high d)
    cert (held_upperBit v n i)
    (Paid.lift_upper P v i) (Paid.lift_mirror P v i) ε he
  filter_upwards [pay, append_bit v n i P.sheet] with u paid add
  unfold d at paid
  rw [position_scale] at paid
  exact paid.trans (add_le_add (add_le_add (sub_le_sub add le_rfl) le_rfl) le_rfl)

set_option maxHeartbeats 1200000 in
theorem digit_bound (v : Params) (P : Paired Z j₀ ρ G) (hP : 2^128 ≤ v.P) :
    let n := block v
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in G,
      (P.old u).H (centerRaw K (table v n)).obj +
        ((∑ i : Index v, BinaryFanPaid.budget (atPosition v i) n) +
          20*(n:ℝ)*v.P + 16*(n:ℝ)) ≤
        P.sheet.center (full v n) u + ε := by
  intro n ε he
  have hN : 0 < v.N := by have := v.budget; omega
  have hd : 0 < ε / (2 * (v.N:ℝ)) := by positivity
  have he' : 0 < ε/4 := by positivity
  have all := eventually_all.mpr fun i => step v P i hd
  filter_upwards [all, table_H v n hP P he', read_price v n P.sheet he', start_free v n P.sheet]
    with u steps upper lower zero
  have sum := telescope (v:=v) (n:=n) (ε:=ε)
    (H := fun i => (P.old u).H (centerRaw K (atBase v n i)).obj)
    (bill := fun i => BinaryFanPaid.budget (atPosition v i) n)
    (I := fun k => P.sheet.center (history v n k) u)
    (Nat.cast_nonneg _) he.le zero steps
  linear_combination sum + upper + lower + upper_reserve_paper v n

theorem from_bits (v : Params) (P : Paired Z j₀ ρ G) : balance v P := by
  intro hP n ε he
  filter_upwards [digit_bound v P hP ε he] with u h
  have nonneg : 0 ≤ (20:ℝ) * n * v.P :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (Nat.cast_nonneg v.P)
  exact le_trans (add_le_add_right
    (add_le_add_left (le_add_of_nonneg_right nonneg) _) _) h

end UniformDigits.Whole
