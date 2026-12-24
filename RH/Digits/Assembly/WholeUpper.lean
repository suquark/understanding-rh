import RH.Digits.Assembly.WholeBound
import RH.Digits.Assembly.WholeTable
import RH.Digits.Assembly.WholeWidths
import RH.Digits.Assembly.WholeTotals
import RH.Digits.Comparison.BinaryBalancePaired
import RH.Bounds.Demand.DemandArray
import RH.Bounds.Demand.DemandExpose

/-! Each position already pays for its two shares. The remaining cost
is the single signed quotient at the destination. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.Whole
open BinaryCompute
open UniformPrice (c)

variable {K : Type} [Field K] {F : Filter (Obj K Plane → ℝ)}
variable {I : Type} [Finite I] [Nonempty I]

/-- Each lane takes one of b integers. The local label records the full vector. -/
theorem copy_range (rows : Direct.Table F) (T : View Plane I) (s : Finset Plane)
    {n b : ℕ} (x : I → Fin n → ℤ) (bound : ∀ l i, 0 ≤ x i l ∧ x i l < b)
    (held : ∀ p ∈ s, T.Has p x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, Direct.valueAt p (T ⊔ View.copy axis x) ≤
      Direct.valueAt p T +
      ((Cell.hull s ⊔ Cell.seg axis).width - (Cell.hull s).width) *
      (n * Real.log b) + ε := by
  let y : I → Fin n → Fin b := fun i l =>
    ⟨(x i l).toNat,by have := bound l i; omega⟩
  have val (i l) : ((y i l).val : ℤ) = x i l := Int.toNat_of_nonneg (bound l i).1
  have hy : T.center.HoldsOn (Cell.hull s) y := by
    apply View.holdsOn_hull_iff.mpr
    intro p hp
    refine .actual fun i j h => ?_
    funext l
    apply Fin.ext
    exact congrArg Int.toNat (congrFun (held p hp h.1) l)
  have rev : View.copy axis x ≤ View.copy axis y := by
    intro p i j h hp
    funext l
    rw [← val i l, ← val j l, h hp]
  have order : T ⊔ View.copy axis x ≤ T ⊔ View.copy axis y := sup_le_sup le_rfl rev
  filter_upwards [Direct.reveal_cell rows T y _ {axis} hy he,Direct.mono rows.toReading order]
    with p fee drop
  rw [View.copies_singleton, Cell.hull_singleton, Nat.card_fun, Nat.card_fin,
    Nat.card_fin, Nat.cast_pow, Real.log_pow] at fee
  exact drop.trans fee

variable (v : Params) (n : ℕ)

/-- Divide by 2^N first, then split off the low m+a bits. -/
theorem k_parts (l : Fin n) (i : Assign v n) :
    k v n l i =
      (2:ℤ)^(v.N-(v.m+v.a)) * (carryCode v n l i - 2^(v.P+1)) + quotientLow v n l i := by
  have hp : (2:ℤ)^(v.m+v.a)*2^(v.N-(v.m+v.a)) = 2^v.N := by
    rw [← pow_add, Nat.add_sub_of_le (by have := v.budget; omega)]
  have eq : dividend v n l i =
      U v n l i + 2^(v.m+v.a) * (2^(v.N-(v.m+v.a)) * (dividend v n l i / 2^v.N)) := by
    rw [← mul_assoc, hp, ← dividend_mod]
    exact (Int.emod_add_mul_ediv _ _).symm
  unfold k carryCode quotientLow
  conv_lhs => rw [eq]
  rw [add_sub_cancel_right, Int.add_mul_ediv_left _ _ (by positivity : (2:ℤ)^(v.m+v.a) ≠ 0)]
  exact add_comm _ _

theorem table_upper (hP : 2^128 ≤ v.P) (rows : Direct.Table F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, Direct.valueAt p (table v n) ≤
      (∑ j : Index v, Direct.valueAt p (atBase v n j)) +
      n * (((v.N-(v.m+v.a):ℕ):ℝ)*c/2 + ((v.P:ℝ)+2)*c) + ε := by
  let A := View.pi (atBase v n)
  let B := A ⊔ View.copy axis (fun i l => carryCode v n l i)
  let D := B ⊔ View.copy axis (fun i l => quotientLow v n l i)
  let d := v.N-(v.m+v.a)
  have compare : table v n ≤ D := by
    intro p i j h
    refine ⟨h.1.1, fun hp => ?_⟩
    funext l
    change k v n l i = k v n l j
    have h₁ : carryCode v n l i = carryCode v n l j := congrFun (h.1.2 hp) l
    have h₂ : quotientLow v n l i = quotientLow v n l j := congrFun (h.2 hp) l
    rw [k_parts, k_parts, h₁, h₂]
  have low : ∀ p ∈ ({xMinus (splitHeight v)} : Finset Plane),
      B.Has p (fun i l => quotientLow v n l i) := by
    intro p hp i j h
    obtain rfl := Finset.mem_singleton.mp hp
    funext l
    have hu : U v n l i = U v n l j := by
      unfold U
      congr 1
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (fun b : Labels v n => ((b l).val : ℤ)) ((h.1 a).2.1 rfl)
    exact congrArg (fun z : ℤ => z / 2^(v.m+v.a)) hu
  have lowRange : ∀ l i, 0 ≤ quotientLow v n l i ∧ quotientLow v n l i < ((2^d:ℕ):ℤ) := by
    intro l i
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact quotientLow_range v n l i
  have codeRange : ∀ l i, 0 ≤ carryCode v n l i ∧ carryCode v n l i < ((2^(v.P+2):ℕ):ℤ) := by
    intro l i
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact carryCode_range v n hP l i
  have hk := copy_range rows A ∅ (fun i l => carryCode v n l i) codeRange
    (fun _ h => (Finset.notMem_empty _ h).elim) (by positivity : (0:ℝ) < ε/2)
  have hc := copy_range rows B {xMinus (splitHeight v)} (fun i l => quotientLow v n l i)
    lowRange low (by positivity : (0:ℝ) < ε/2)
  filter_upwards [Direct.batch rows (atBase v n),hk,hc,Direct.mono rows.toReading compare]
    with p price pb pc lower
  simp only [Cell.hull_empty, sup_eq_right.mpr (Cell.zero_le _), Cell.width_seg, norm_axis,
    Cell.width_zero, sub_zero, one_mul, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat,
    Nat.cast_add] at pb
  rw [Cell.hull_singleton, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at pc
  have c0 : 0 ≤ c := by linarith only [UniformPrice.c_bounds.1]
  have small := mul_le_mul_of_nonneg_right (quotient_width (splitHeight v))
    (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (Nat.cast_nonneg d) c0))
  change Direct.valueAt p A = _ at price
  change Direct.valueAt p B ≤ _ at pb
  change Direct.valueAt p D ≤ _ at pc
  unfold c at small ⊢
  unfold d at pc small
  linarith only [small,price,pb,pc,lower]

section Paired
open Envelope Unified NumberField Thermal.Witness Unified.Observation
open Certified.RationalRead.LocalBound.FiniteDemand

theorem table_H (hP : 2^128 ≤ v.P)
    {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j₀ : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2} (P : Paired Z j₀ ρ G)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in G, (P.old u).H (centerRaw K (table v n)).obj ≤
      (∑ j : Index v, (P.old u).H (centerRaw K (atBase v n j)).obj) +
      n * (((v.N-(v.m+v.a):ℕ):ℝ)*c/2 + ((v.P:ℝ)+2)*c) + ε :=
  eventually_map.mp (table_upper v n hP (BinaryBalance.direct P) he)

end Paired
end UniformDigits.Whole
