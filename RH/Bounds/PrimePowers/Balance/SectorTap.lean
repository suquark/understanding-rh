module
public import RH.Bounds.PrimePowers.Balance.SectorTerms

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] {p : ℕ} {D : LocalData R K p} {t : ℝ}

namespace Comparison
variable {J : Comparison G D t L}
    {X Y : Type} {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
    {w v : BoseWeight K L X} {a b : ℝ}

open LocalData
variable [CharZero K] {A B : ℝ → ℝ} {x y z η : Signal R L X} {f g : PL} {n : ℕ}

variable [Fact p.Prime]

def Insert (D : LocalData R K p) (t : ℝ) (V : AbsoluteValue K ℝ)
    (F : WRead G R K L) : Prop :=
  ∀ {X : Type} [Finite X] (T : Bose R L X) (q : Bool) (w : BoseWeight K L X)
    {z : Signal R L X} {a : Pair}, T.Taps z a → z.Vanishes →
    (∀ j, Real.log (V (PowerSeries.coeff j (D.basis q))) ≤ j * a.b / t) →
    F.run T (w * D.atom q z) ≤ F.run T w

open Score
variable {q : Bool}

theorem free_insert [Finite X]
    (hot : Insert D t J.P J.hot) (cold : Insert D t J.H J.cold)
    {U : J.Space X} {a : Pair}
    (hz : ∀ r, (U.atScale r).Taps z (Score.shift (r*D.balance n q) a)) (h0 : z.Vanishes)
    (ha : n * D.beta ≤ a.b) :
    J.Paid U (D.atom q z) 0 := by
  intro w δ hw
  rw [add_zero]
  refine le_trans ?_ (hw.base.trans (add_le_add_left ?_ _))
  · refine hot _ q w (hz 1) h0 (fun j => ?_)
    rw [shift_b,one_mul]
    refine (J.scalar.rate q n j).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left ha _) (Nat.cast_nonneg j)) J.scalar.pos.le
  · have h' := cold _ q (w * D.atom q z) (hz (D.fraction t)).neg h0.neg
      (fun j => (J.scalar.rate_scaled q n j).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_left ha _) (Nat.cast_nonneg j)) J.scalar.pos.le))
    rwa [mul_assoc,D.atom_neg _ h0,mul_one] at h'

theorem Rated.tap (hot : Insert D t J.P J.hot) (cold : Insert D t J.H J.cold)
    {a : Pair} (hx : T.Taps x a) : J.Rated q T n x a.pl 0 := by
  intro _ _ _ _ he _ δ hη
  refine free_insert (a:=⟨a.site,n*D.beta+δ⟩) hot cold (fun r => ?_)
    (hη.vanish.mul_left _) (le_add_of_nonneg_right hη.pos.le)
  have ht := Bose.Taps.mul (a:=a.b) ((old_taps he r).taps hx) (hη.of_pair r)
  rw [← add_assoc,add_sub_cancel] at ht
  exact ht

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
