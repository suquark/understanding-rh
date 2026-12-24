import Supplement.Sector.TicketSelected

/- Go from a retained printed member back to the exact pair of live sectors
   in the ordinary and binary graded arrays, preserving both total vectors. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.Issue ExactPrice.RationalOnly
open Thermal.Witness UniformDigits.BinomialRead Primes Unified.Observation
open UniformDigits UniformDigits.BinaryCompute UniformDigits.Whole Disk.Binary
open TicketAmounts
namespace TicketInput.Program

attribute [local instance] nf pb

noncomputable section
variable (v : Params) (n : ℕ) (T : Restart.Table) (s : LayerScale)
    {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer)

def reference : ℝ :=
  ∑ i, (printedMask v n s reg i).dummy (TicketAmounts.k v n T s (width v))

def budget : ℝ := (∑ i, (plan v n reg i).price) - (∑ i, (plan v n reg i).gap (TicketAmounts.k v n T s (width v)))

set_option maxHeartbeats 2000000 in
theorem genuine (r : TicketLower.WithTotals (Axis v n T)) (hn : 0 < r.N)
    (out : sector v n T s r.N r.powers r.degrees = (r.array,r.score))
    (odd : TicketLower.hasOdd r.array = true) :
    let B := array v n T s reg Lists.inclusion
    let F := array v n T s reg Lists.modTwo
    ∃ b : B.LiveTest, ∃ f : F.LiveTest,
      b.val = f.val ∧ b.val.1 = r.N ∧
      b.val.2.2 ∘ powersEquiv v n T s reg ht = r.powers ∧
      b.val.2.1 ∘ rowsEquiv v n T s reg ht = r.degrees ∧
      RationalRead.seen identify r.array =
        seen (B.sectorView b.val.1 b.val.2) (B.sector b.val.1 b.val.2) ∧
      r.score.val = B.score b.val.2 := by
  classical
  intro B F
  let E := powersEquiv v n T s reg ht
  let R := rowsEquiv v n T s reg ht
  let D : Graded.Deg (rowIndex v n s reg) (powerIndex v n s reg) :=
    (Finsupp.equivFunOnFinite.symm (r.degrees ∘ R.symm),
      Finsupp.equivFunOnFinite.symm (r.powers ∘ E.symm))
  have a : D.2 ∘ E = r.powers := by ext; simp [D]
  have d : D.1 ∘ R = r.degrees := by ext; simp [D]
  have read :
      RationalRead.seen identify (sector v n T s r.N (D.2 ∘ E) (D.1 ∘ R)).1 =
        seen (B.sectorView r.N D) (B.sector r.N D) ∧
      (sector v n T s r.N (D.2 ∘ E) (D.1 ∘ R)).2.val = B.score D :=
    compiled v n T s reg ht r.N D
  rw [a,d,out] at read
  let k₀ := TicketAmounts.k v n T s (width v)
  have parity := TicketLower.odd_sector identify Lists.inclusion Lists.modTwo
    (arrays v n s reg) k₀ r.N D (s:=r.array)
  let f : F.LiveTest := ⟨⟨r.N,D⟩,hn,(parity read.1).mp odd⟩
  obtain ⟨b,eq,_⟩ := same_sector Lists.observations (arrays v n s reg) k₀ f
  refine ⟨b,f,eq,?_⟩
  rw [eq]
  exact ⟨rfl,a,d,read⟩

end
end TicketInput.Program
