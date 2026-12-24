import RH.Bounds.PrimePowers.Readout.SinglePlan
import RH.Bounds.PrimePowers.Readout.BinaryReadPrice
import RH.Bounds.PrimePowers.Readout.BinaryIncome
import RH.Bounds.PrimePowers.Readout.BinomialFull
import RH.Bounds.PrimePowers.Schedule.BinaryExchangeInstalled
import RH.Digits.Assembly.WholeBound

/-! Paying for all bits of the table, including the units bit. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField PriceDescent.Window Panel
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness Primes Activation Disk.Binary
open scoped Classical

namespace UniformDigits.Whole.End.Single
open BinaryCompute BinomialRead
open BinaryAngles (Idx)
variable (v : Params) (n : ℕ) {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod 2)) (ρ : 𝓞 ℚ →+* ZMod 2)

theorem output_range (l : Fin n) (a : Assign v n) :
    0 ≤ y v n l a ∧ y v n l a < 2^(m v.J v.t + extra) := by
  have h : v.a ≤ extra := Nat.mul_le_mul_left 1024 v.fixed
  have width := Nat.add_le_add (BinaryExchange.size_eq v).le h
  have hy := y_range v n l a
  exact ⟨hy.1,hy.2.trans_le (pow_le_pow_right₀ (by norm_num) width)⟩

theorem recovery (H : ℕ) :
    let w := m v.J v.t+extra
    let A := plan v n reg
    ∀ᶠ t : ℝ in atTop, let T := ((table v n).maskBose (Rows.mask A n w H)
      (letters (𝓞 ℚ) (Rows.signal A n w (x v n) (y v n) ∘ Sigma.fst)
        (Rows.number A n w ∘ Sigma.fst))).map ρ
      showRows G (fun (_:Unit) => J.center (full v n)) +
        value G (∑ i, (Rows.mask A n w H i).dummy t) ≤
        J.toFamily.graded (T.graded t) + value G ((∑ i, (A i).gap t) + 1) := by
  intro w A
  have full' : table v n ⊔ Rows.bits A n w (x v n) (y v n) = full v n := by
    have e := Rows.full_eq v n A (fun _ => rfl) (fun _ => rfl)
    rw [Rows.targets A n _ _ _ (y_range v n)] at e
    rw [Rows.targets A n w _ _ (output_range v n)]
    exact e
  let cut (i : Idx v n) := (A i).limit
  let c := (∑ i, ((A i).e : ℝ) * cut i) + (n:ℝ)*w
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop c] with t ht hc
  have h := Rows.read_price A n w H J ρ (table v n) (x v n) (y v n) ht hc
  dsimp only at h
  rw [full'] at h
  exact h

end UniformDigits.Whole.End.Single
end
