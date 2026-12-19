module
import all RH.Digits.Addition.Diagonal
import RH.Digits.Labels.Representation
import RH.Digits.Arithmetic.Residue
import RH.Geometry.Width.Width
public import RH.Digits.Addition.RawGrowing
import all RH.Digits.Sharing.DemandPairInitial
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

open Read Profile

omit [NumberField K] in
theorem Packed.first_exact
    (fit : Fits Q D plan s)
    (hr : (ReadFrame.atDepth s.N).Good) (n : ℕ) :
    (Packed.mk _ _ (RowBook.first Q.q s.m plan.extra n
      (fun z => (Q.rep (s.m+plan.extra) z).val.num) (ReadFrame.anchorsQ s.N))).Growing
      Z Q plan D s s.m J := by
  let r := ReadFrame.atDepth s.N
  dsimp only [Growing]
  refine ⟨inferInstance,inferInstance,inferInstance,
    diagonal Q plan s.m n r.anchors, emptyLows Q plan s.m n, joined Q plan s.m, joined Q plan s.m,
    RowBook.first_ok Q plan s.m n _ s.L (ReadFrame.anchorsQ_exact s.N),
    ?_,fun _ _ hu _ _ h => congrArg _ ((rel_diagonal ..).mp h hu),Activation.LowSensors.base _,
    joined_width Q plan s.m,
    fun i e => (joined_width Q plan s.m i e).mono fit.initial,?_,?_⟩
  · constructor
    · exact fun i => i.elim
    · rw [Fintype.sum_empty]; positivity
    · rw [Fintype.card_empty, Nat.cast_zero]; positivity
    all_goals exact fun i => i.elim
  · apply Direct.WindowCost.extraCost.mono (Direct.WindowCost.noCharge (Direct.WindowCost.tensor
      (Direct.WindowCost.labels Z J _ r.anchors) (Direct.WindowCost.labels Z J _ r.anchors)))
    exact mul_nonneg (Nat.cast_nonneg n) (div_nonneg (credit_nonneg s.m_le_N) (by norm_num))
  rw [final_diagonal,charge,Fintype.sum_empty]
  filter_upwards [price_diagonal_pair (J:=J) plan s.m n (insert finalSite r.anchors),
    price_diagonal_pair (J:=J) plan s.m n r.anchors,
    read_from_sites_pair (J:=J) plan s.m n (insert finalSite r.anchors) r.shares]
    with u a b c
  rw [a,b,sub_zero]
  refine le_trans ?_ (add_le_add le_rfl c)
  rw [span_mass]
  -- Initial block: the gain from holding at the final site, plus
  -- the cost of reading afterwards, together collect at least one aperture.
  have block :
      apertureMass ≤
        (r.F ⊔ Profile.span (insert finalSite r.anchors)).mass - (Cell.hull r.anchors).width := by
    rw [← span_mass]
    exact hr.integral.trans <| sub_le_sub (Profile.mass_mono
      (sup_le_sup le_rfl (Profile.span_mono (Finset.subset_insert _ _)))) le_rfl
  -- Extra digits: only the holding gain.
  have extraBlock :
      (Cell.hull r.anchors).width + apertureMass / 100 ≤
        (Cell.hull (insert finalSite r.anchors)).width := by
    rw [Cell.hull_insert, sup_comm]
    exact hr.width
  unfold quota
  unfold ReadFrame.F at block
  have := log_q_pos Q
  have loss := mul_nonneg (credit_nonneg s.m_le_N) (penalty_nonneg Q)
  linear_combination (n : ℝ) * s.m * log Q.q * block +
    (n : ℝ) * plan.extra * log Q.q * extraBlock + (n : ℝ) * loss

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
