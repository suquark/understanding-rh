module
public import RH.Bounds.Estimates.RateSensor
public import RH.Bounds.Assembly.DemandRespond
public import RH.Bounds.Assembly.DirectCollect
public import RH.Digits.Residues.Survey.ResidueRoster
public import RH.Certificates.Tables.BillSigns
public import RH.Bounds.Reading.CoverSector
public import RH.Bounds.Reading.ExactFinal
import all RH.Bounds.Reading.ExactFinal
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows 
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open Unified.Observation
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

open Certified.RationalRead

variable {L : Type} [Fintype L] {Q : DigitPrime ℚ}

open ExactPrice.Pullback

def blockTest (q : ℕ) [Fact q.Prime] {X : Type} {S : Sensors (𝓞 ℚ) X}
    (table book : DigitLabels.Data X) (marks : ExactPrice.Offset.Roster S)
    (H : S.I → ExactPrice.Temperatures.Height) (cost : Estimate)
    (total : ℚ) (T d : ℕ) : ExactPrice.Residue.Sweep q :=
  chargeTest q (marks.raw table) (ExactPrice.Temperatures.moves marks H T)
    (line book (cost.sub (Estimate.rational total))) d

lemma Paired.block (D : Paired Z j Q.res G) (w : ℚ ≃+* K)
    (W V : View Plane L) (m : ℕ) (S : Sensors (𝓞 ℚ) L)
    (table : DigitLabels.Data L) (printed : DigitLabels.Shows table.cols V.center)
    (marks : ExactPrice.Offset.Roster S)
    (H : S.I → ExactPrice.Temperatures.Height)
    (hH : ∀ i, (H i).Matches (S.tent i)) (T : ℕ) (ht : 0 < (T:ℝ)) {a : ℝ}
    (book : DigitLabels.Data L) (same : DigitLabels.Shows book.cols W.center)
    (cost : Estimate) (ok : cost.Gets a) (cap : ℚ) (large : roof S / (T:ℝ) ≤ cap)
    (done : Costs G (fun (_:Unit) u => (D.old u).H (centerRaw K W).obj + a)
      (D.sheet.net Q.res V S.masks S.z T) (m * (roof S / (T:ℝ)))) :
    ∀ d, (blockTest Q.q table book marks H cost (m * cap) T d).Ready := by
  let total : ℚ := m * cap
  have quoted : Quotes w (line book (cost.sub (Estimate.rational total)))
      (fun x => x.H (centerRaw K W).obj + a + -(total:ℝ)) := by
    simp only [add_assoc]
    exact line_ok w book same (ok.sub (Estimate.gets_rational total))
  have named := ExactPrice.Temperatures.moves_ok marks H hH V T (by exact_mod_cast ht)
  apply D.charge_sectors V S.masks S.z T (marks.fits table V T printed) (w:=w)
    (ExactPrice.Temperatures.moves marks H T) named
    (A := fun x => x.H (centerRaw K W).obj + a) (c:=(total:ℝ)) _ quoted
  rw [show (total:ℝ) = m * (cap:ℝ) by simp [total]]
  exact done.mono (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
