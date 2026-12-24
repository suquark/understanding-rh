-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Detection.RationalProgram
public import RH.Certificates.Moves.RawWin

/-! Every emitted row has the same truth value as an actual geometric
test, at every tolerance and for every price table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
open Certified.RationalRead
namespace ExactPrice.RationalOnly

variable {K : Subfield ℂ} (w : ℚ ≃+* K)

theorem named_legal {r : RowCode} (h : Recipe (r.rename (RationalRead.seen w))) :
    Legal w r := ⟨_,h,fun δ p => (Test.rename_ok _ _ p δ).symm⟩

theorem Request.legal (c : Request) {r : RowCode} (ok : c.emit = some r) :
    Legal w r := by
  rcases c with ⟨c,d,n⟩ | ⟨c,d⟩ |
      ⟨⟨c,u⟩,a,b⟩ | ⟨u,k,d⟩ | D
  · rw [emit] at ok
    split at ok
    · next h =>
      cases ok
      exact named_legal w (Recipe.restrict ((RawRestrict.wins_iff w c d).mpr ⟨n,h⟩))
    · contradiction
  · simp only [emit,Bool.and_eq_true] at ok
    split at ok
    · next h =>
      cases ok
      have test := Recipe.multiply ((RawMove.live_iff w c).mp h.1) ((RawMove.live_iff w d).mp h.2)
      rw [← RawMove.product_eq] at test
      exact named_legal w test
    · contradiction
  · rw [emit] at ok
    split at ok
    · next h =>
      cases ok
      exact named_legal w (RawMove.linear_sound w c u h.1 h.2.1 h.2.2)
    · contradiction
  · rw [emit] at ok
    cases ok
    obtain ⟨lo,hi,_⟩ := span_spec u d
    have test := Recipe.wire (K:=K) _ _ (Fin k) _ _ lo hi
    rw [Nat.card_fin,← RawLabel.edge_eq w u (Equiv.refl (Fin k))] at test
    exact named_legal w test
  · rw [emit] at ok
    split at ok
    · next h =>
      cases ok
      exact RawWin.sound w D h
    · contradiction

theorem approved (n : GroundInput) {r : RowCode} (hr : r ∈ requests n) : Legal w r := by
  obtain ⟨c,_,ok⟩ := List.mem_filterMap.mp hr
  exact c.legal w ok

end ExactPrice.RationalOnly
end
