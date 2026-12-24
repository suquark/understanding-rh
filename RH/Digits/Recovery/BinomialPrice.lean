-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Digits.Recovery.BinomialWire

/-! Add a binomial row and retain the exact reference charge. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical

namespace UniformDigits.BinomialRead

variable {L X : Type} [Finite L] {U : Bose ℚ L X}
    {A B : Pair} {Y : Signal ℚ L X}

def scaled (A : Pair) (k : ℕ) : Pair := ⟨A.site,(k:ℝ)*A.b⟩

/-- At the power site we may lower the intercept. The coefficient
site is unchanged. -/
def FitsWire (M : Mask) (A B : Pair) : Prop :=
  ∃ c, c ≤ A.b ∧ SingleWire M ⟨A.site,c⟩ B

lemma read_mask (z : L → ℤ) (k : ℕ)
    (head : U.Taps (intSig z + Y) A) (tail : U.Taps Y B)
    (loc : U.label.center.Holds B.site z)
    (ha : A.b ≤ 0) (hb : 0 ≤ B.b) (M : Mask)
    (fit : FitsWire M (scaled A k) B) :
    Translation U M (intSig (fun l => Ring.choose (z l) k)) := by
  obtain ⟨c,hc,w⟩ := fit
  obtain ⟨G,H,pg,ph,eq⟩ := split_taps z (k:=k) head tail loc ha hb
  exact ⟨_,_,w,G,H,pg.lower hc,ph,eq⟩

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K)
    {t : ℝ} (ht : 0 < t)

variable {α β : Type} [Fintype α] [Fintype β] (V : View Plane L)
    (M : α → Mask) (x : α → L → 𝓞 ℚ) (N : β → Mask) (y : β → L → 𝓞 ℚ)

def lift (x : α → L → 𝓞 ℚ) (j : α) := algebraMap (𝓞 ℚ) ℚ ∘ x j

/-- Both rate lists use the original integral entries. Only geometric
domination between those lists uses rational coefficients. -/
theorem measured_eq (t : ℝ) :
    showRows (plus Z) (rate (ints i) V M x t) =
      measured (coldReadout Z i t) (Bose.empty ℚ V) M
        (fun j => Signal.C (lift x j)) t := by
  have eq : (V.maskBose M x).reader t Z (ints i) =
      (V.maskBose M (lift x)).reader t Z i := by
    refine congrArg (fun U : Bose K L (Empty ⊕ (Σ j, (M j).Y)) => Graded.reader Z (U.graded t)) ?_
    rw [View.map_maskBose,View.map_maskBose]
    rfl
  rw [measured,bill,finsum_eq_sum_of_fintype]
  change _ = (V.maskBose M (lift x)).reader t Z i + _
  rw [← eq,Bose.reader,Graded.reader,add_value]
  rfl

end UniformDigits.BinomialRead
end
