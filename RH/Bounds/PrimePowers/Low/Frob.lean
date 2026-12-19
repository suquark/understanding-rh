module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Bounds.PrimePowers.Sensors.Read
public import RH.Coefficients.Phase.Defs
public import RH.Analysis.Windows.Dirichlet
public import RH.Tensor.Scalars.Value

/-!
# Frobenius tag certificate of a sensor

A sensor gives a tag of order one at each prime. Reduction of an integer
to its p-th power preserves its residue. This permits the same signal on
the rescaled tent.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField Primes
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {K : Type} [Field K] [NumberField K]
variable {L X : Type} {v : FinPlace K}

open IsLocalRing

/-- Integer exponents ensure that value less than one means value at most p⁻¹.
The quotient by p therefore belongs to the same valuation ring. -/
lemma divide_local (x : v.whole) (hx : residue _ x = 0) :
    (v.resPrime.val : v.whole) ∣ x := by
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff] at hx
  have hp : (v.resPrime.val:K) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
  have h : v.reading (x:K) ≤ v.reading v.resPrime.val := by
    rw [v.valuation_resPrime,FinPlace.e,Nat.cast_one]
    by_cases hz : v.reading (x:K) = 0
    · rw [hz]
      exact zero_le
    have neg : WithZero.log (v.reading (x:K)) < 0 :=
      (WithZero.log_lt_iff_lt_exp hz).mpr hx
    rw [← WithZero.exp_log hz,WithZero.exp_le_exp]
    omega
  have hy : v.reading ((x:K)/v.resPrime.val) ≤ 1 := by
    rw [map_div₀,div_le_one₀ (by simpa [zero_lt_iff] using hp)]
    exact h
  refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
  simpa using (mul_div_cancel₀ (x:K) hp).symm

namespace Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Divide once in the global integer ring, then send the quotient to each place. -/
lemma Has.root_at {S : Sensors (𝓞 K) L} {z : L → 𝓞 K} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    ((S.map v.toWhole).bose V).Tag v.resPrime.val 1 (Signal.C (v.toWhole ∘ z))
      (t.mask.profile.rescale v.resPrime.val) := by
  apply Bose.Tag.frob ((h.map _).read V)
  · have hd (l : L) : (v.resPrime.val : 𝓞 K) ∣ (z l)^v.resPrime.val - z l := by
      letI : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
      obtain ⟨n,hn⟩ := OAI.NumberTheory.Transcendence.Arith.integer_coordinates v.decode.symm (z l)
      have hd' : (v.resPrime.val : ℤ) ∣ n ^ v.resPrime.val - n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [ZMod.pow_card]
      simpa only [map_natCast, map_sub, map_pow, hn] using
        map_dvd (Int.castRingHom (𝓞 K)) hd'
    choose a ha using hd
    have eq : (v.toWhole ∘ z)^v.resPrime.val - v.toWhole ∘ z =
        v.resPrime.val * (v.toWhole ∘ a) := by
      funext l
      simpa only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.natCast_apply,Function.comp_apply,
        map_pow,map_mul,map_sub,map_natCast] using congrArg v.toWhole (ha l)
    exact ⟨Signal.C (v.toWhole ∘ a), by rw [← map_pow, ← map_sub, eq, map_mul, map_natCast]⟩
  · intro P
    have hp : (v.resPrime.val : ℝ) ≠ 0 := by exact_mod_cast v.resPrime.property.ne_zero
    rw [PL.rescale_apply, mul_div_cancel₀ _ hp, Nat.cast_smul_eq_nsmul]

end Activation.Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
