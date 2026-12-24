import RH.Bounds.PrimePowers.Readout.Neighbors
import RH.Bounds.PrimePowers.Readout.WireTable

noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window Panel Bose
open RampBand
open scoped Classical
namespace UniformDigits.BinomialRead

namespace Intervals
variable (A : Intervals)
def upper := 1 + A.V * finSup A.R
def limit := ((A.B.card:ℝ)+1) * A.upper

lemma cap (i : A.Key) : A.backCost i ≤ A.upper := by
  have le : A.h ≤ A.V := le_add_of_nonneg_left A.pos.le
  exact (mul_le_mul le (le_finSup A.R i) (A.right i).le A.Vpos.le).trans
    (le_add_of_nonneg_left zero_le_one)
end Intervals

namespace Rows
variable {ι L : Type} (A : ι → Intervals) (n w H : ℕ)
def row : Index A n w → Pair
  | ⟨.inl ⟨i,d⟩,k⟩ => ((A i).tent d k).row.pair
  | ⟨.inr _,_⟩ => (outputMask H).row ()

def loc : Index A n w → Pair
  | ⟨.inl ⟨i,d⟩,k⟩ => (((A i).tent d k).head ()).pair
  | ⟨.inr _,_⟩ => (outputMask H).head ()


def dest (i : Index A n w) : Plane := (loc A n w H i).site

def cost : Index A n w → ℝ
  | ⟨.inl ⟨i,j⟩,k⟩ => (A i).power j k
  | ⟨.inr _,_⟩ => seed H / 64

def nextCost : Index A n w → ℝ
  | ⟨.inl ⟨i,j⟩,k⟩ => (A i).retained j k
  | ⟨.inr _,_⟩ => seed H / 64

theorem separated (i : Index A n w) : -(cost A n w H i) < (row A n w H i).b := by
  rcases i with ⟨⟨u,j⟩|p,k⟩
  · exact (((A u).tent j k).mask.head_lt () ())
  · exact (outputMask H).head_lt () ()

theorem separated' (i : Index A n w) : -(nextCost A n w H i) < (row A n w H i).b := by
  refine lt_of_le_of_lt (neg_le_neg ?_) (separated A n w H i)
  rcases i with ⟨⟨u,j⟩|p,k⟩
  · exact (A u).retain_le j k
  exact le_rfl

theorem old_eq : mask A n w H = Columns.wires (row A n w H) (dest A n w H)
    (cost A n w H) (separated A n w H) := by
  funext i
  rcases i with ⟨⟨u,j⟩|p,k⟩
  · dsimp only [mask, Columns.wires, Activation.Tent.mask, Intervals.tent, Activation.Tent.straight,
      row, dest, loc, cost, Intervals.power]
    congr 1
    funext _ k
    exact Empty.elim k
  · rfl

def reserve := Columns.wires (row A n w H) (dest A n w H)
  (nextCost A n w H) (separated' A n w H)

def priceAt (s : Finset (Bit A n w)) (i : Index A n w) :=
  if i.1 ∈ s then nextCost A n w H i else cost A n w H i

def bitAt (z : Bit A n w → L → ZMod 2) (s : Finset (Bit A n w)) (i : Index A n w) :=
  if i.1 ∈ s ∧ i.1.isLeft then 0 else z i.1

def expense : Bit A n w → ℝ := Sum.elim (fun i => (A i.1).limit) (fun _ => 1)

variable [Fintype ι]

private theorem block_size (b : Bit A n w)
    (S : Index A n w → Prop) (hs : ∀ i, S i ↔ i.1 = b) :
    (Finset.univ.filter S).card = Fintype.card (Keys A n w b) := by
  rw [Finset.card_filter,Fintype.sum_sigma,Finset.sum_eq_single b]
  · simp [hs]
  · intro i _ h; simp [hs,h]
  · simp

theorem bill_eq (i : ι) (j : Fin (A i).e) :
    Columns.bill (fun k : Index A n w => k.1 = .inl ⟨i,j⟩) (A i).upper =
      expense A n w (.inl ⟨i,j⟩) := by
  unfold Columns.bill

  rw [block_size A n w (.inl ⟨i,j⟩) _ (fun _ => Iff.rfl)]
  simp [Keys,expense,Intervals.limit,Primes.Band.card,Intervals.Key]
  exact Or.inl (Fintype.card_coe _)

end Rows
end UniformDigits.BinomialRead
end
