module
public import RH.Certificates.Moves.RawMove
public import RH.Prices.Station.TrialRule

/-! The layout and first coefficient list are already in the raw code.
Adjoin just the second list and compute the shared bit on the active sites. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawWin
open ExactPrice
open scoped Certified.RationalRead.Sparse

abbrev Data := Σ x : RawCode, Fin x.n → ℚ

def total (D : Data) := write D.1 (D.1.coeff + D.2)

def check (D : Data) : Bool := live (total D).coeff

def order (c : RawCode) : List Grid :=
  (((List.finRange c.m).filter (fun i => decide (∃ x y, c.color i x ≠ c.color i y))).map c.site).dedup

def fee (c : RawCode) := gridBit (order c).get

def win (D : Data) : ExactPrice.Test RawCode :=
  pairTest (total D) D.1 (write D.1 D.2) (fee D.1)

theorem order_inj (c : RawCode) : Function.Injective (order c).get :=
  List.nodup_iff_injective_get.mp (List.nodup_dedup _)

theorem marks_order (c : RawCode) : marks (order c).get = support c := by
  ext i
  simp only [marks,Finset.mem_image,Finset.mem_univ,true_and,← List.mem_iff_get]
  simp [order,support]

theorem fee_eq {K : Subfield ℂ} (w : ℚ ≃+* K) (c : RawCode) :
    seen w (fee c) = sharedBit K (sites (support c)) := by
  exact (gridBit_eq _ w (order_inj c)).trans (by rw [marks_order])

end Certified.RationalRead.RawWin
end
