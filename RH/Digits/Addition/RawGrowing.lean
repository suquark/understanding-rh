module
public import RH.Digits.Rows.RawUnit
import all RH.Digits.Progress.DemandPairAdvance
import all RH.Digits.Addition.Estimates
import all RH.Digits.Addition.Successor

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes Activation.LowSensors Observation
open PriceDescent.Window Thermal.Witness Resonance
variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
  {J : Ice G (ZMod Q.q)} {plan : Plan} {r : ReadFrame} {D n : ℕ}
  {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {V : View Plane E}
  {a : ι → Low Q E} {y w : Fin n → E → 𝓞 ℚ}

variable {Z : Kit K} {d : Digit s}

namespace Packed
/-- A certificate for this particular printed prefix. The signed
arrays in the prefix give the old output and current accumulator. -/
def Growing (Z : Kit K) (Q : DigitPrime ℚ) (plan : Plan) (D : ℕ)
    (s : Scale Q.q sa) (j : ℕ) (J : Ice G (ZMod Q.q)) (a : Packed n) : Prop :=
  ∃ (_ : Finite a.E) (_ : Nonempty a.E) (_ : Fintype a.I)
    (V : View Plane a.E) (lows : a.I → Low Q a.E) (y w : Fin n → a.E → 𝓞 ℚ),
    a.book.Presents s.L V lows y w ∧
    LowOK V n lows ((j : ℝ) * ((s.m : ℝ) * (s.b : ℝ) ^ 10))
      ((j : ℝ) * (s.m : ℝ) ^ (100*D)) ∧
    (∀ i u, u ∈ (ReadFrame.atDepth s.N).anchors → V.Has u (y i)) ∧
    Activation.LowSensors.middle (Q:=Q) s V lows (w-y) ∧
    (∀ i e, WidthLE (y i e) (outputWidth Q plan s.m)) ∧
    (∀ i e, WidthLE (w i e) (accWidth Q plan s j)) ∧
    Direct.WindowCost.extraCost Z J V (n * (credit s.N j / 256)) ∧
    ∀ᶠ u in G, n * quota Q plan s j ≤
      J.center (V.withFinal lows y) u - J.center V u - charge lows +
      J.maskCost (V.withFinal lows y) (residue Q j w) (ReadFrame.atDepth s.N).shares u

omit [NumberField K] in
theorem next (x : Packed n) (f : Addend n)
    (reach : x.Growing Z Q plan D s d.j J) (hn : 0 < n)
    (fit : Fits Q D plan s) (hpad : d.pad.val = plan.pad)
    (valid : f.Covers Z Q D d J) :
    (x.join f).Growing Z Q plan D s (d.j+1) J := by
  obtain ⟨_,_,_,V,a,y,w,old,low,has,tag,output,width,prev,price⟩ := reach
  obtain ⟨_,_,_,W,b,z,fresh,lo,readable,height,cheap,inc⟩ := valid
  have next : Direct.WindowCost.extraCost Z J (V.prod W) (n * (credit s.N (d.j+1) / 256)) := by
    refine (prev.prod cheap).mono ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (credit_for_split d) (Nat.cast_nonneg n)
  let lows : x.I ⊕ f.I → Low Q (x.E × f.E) :=
    Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd)
  have hfst : V.comap Prod.fst ≤ (V.prod W).center := le_sup_left.trans le_sup_left
  have hsnd : W.comap Prod.snd ≤ (V.prod W).center := le_sup_right.trans le_sup_left
  dsimp only [Packed.join,Growing]
  refine ⟨inferInstanceAs (Finite (x.E × f.E)),inferInstanceAs (Nonempty (x.E × f.E)),
    inferInstanceAs (Fintype (x.I ⊕ f.I)),V.prod W,lows,
    fun i => y i ∘ Prod.fst, fun i t => w i t.1 + z i t.2,
    RowJob.attach_ok _ old fresh,?_,fun i u hu _ _ h => has i u hu h.1,
    Activation.LowSensors.combine (d.j-s.m) tag readable,fun i t => output i t.1,
    fun i t => (width i t.1).add_of_le (height i t.2) (fit.step d hpad),next,?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, one_mul]
    exact low_sum (low.pull hfst) (lo.pull hsnd) (by positivity) (by positivity)
  have hp :
      (V.prod W).withFinal lows (fun i => y i ∘ Prod.fst) =
      (V.withFinal a y).prod (W.withLows b) := by
    ext
    constructor
    · rintro ⟨⟨⟨hv, hw⟩, hab⟩, hy⟩
      exact ⟨⟨⟨hv, fun i => hab (.inl i)⟩, hy⟩, hw, fun j => hab (.inr j)⟩
    · rintro ⟨⟨⟨hv, ha⟩, hy⟩, hw, hb⟩
      exact ⟨⟨⟨hv, hw⟩, Sum.forall.mpr ⟨ha, hb⟩⟩, hy⟩
  filter_upwards [price,inc (V.withFinal a y) w,J.center_prod V W,
    J.center_prod (V.withFinal a y) (W.withLows b)] with u p q h c
  rw [hp,c,h]
  unfold lows
  rw [charge_sum,charge_comap,charge_comap]
  have reserve : 1/((s.N^2:ℕ):ℝ) ≤ n*(1/((s.N^2:ℕ):ℝ)) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
  linear_combination p + q + (n : ℝ) * schedule_finite Q plan d + reserve

end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
