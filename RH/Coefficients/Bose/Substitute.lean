module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Bose.Face

public import RH.Coefficients.Bose.ShiftCost
public import RH.Coefficients.Bose.ShiftBasic

/-! Translation in fresh variables with polynomial coefficients. -/

public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Slices
variable {K L X Y : Type} [CommRing K]

open MvPolynomial in
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = p ∧ embed (translate (fun y => z y l) q) =
        aeval (fun i => Signal.shiftVar z i l) p := by
  induction p using MvPolynomial.induction_on with
  | C x => exact ⟨C (C x), by simp [embed_C]⟩
  | add _ _ ih ih' =>
    obtain ⟨q,hq,ht⟩ := ih
    obtain ⟨r,hr,hu⟩ := ih'
    exact ⟨q+r, by simp only [map_add,hq,ht,hr,hu,and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q,hq,ht⟩ := ih
    rcases i with x | y
    · exact ⟨q * C (MvPolynomial.X x), by simp [hq,ht,embed_C,Signal.shiftVar,Signal.var_apply]⟩
    · exact ⟨q * MvPolynomial.X y, by
        simp [hq,ht,embed_X,embed_C,Signal.shiftVar,Signal.var_apply,Signal.rename_apply,add_comm]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
