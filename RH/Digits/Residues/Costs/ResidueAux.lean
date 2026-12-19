module
public import RH.Prices.Places.Slopes.PlainGate

/-! The same ordered list of rational branches feeds the auxiliary computation
and its comparison with the mask. The added row is always at 1/100. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Activation.Extraction DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow
namespace ExactPrice.Offset.Auxiliary

variable {L : Type} (r : Lane (𝓞 ℚ) L)

structure DataOf where
  sl : ∀ i, Slopes (r.used.get i)
  order : ∀ j, BranchOrder (r.used.get j)

abbrev X := ExactPrice.FiniteSlopes.Secondary.Row r.used.length
abbrev I := Empty ⊕ (Σ j, (r.catalyst j).Tap)
noncomputable abbrev C := (⊥ : View Plane ↥r.b.Z).maskBose r.catalyst
    (fun _ => (Subtype.val : r.b.Z → 𝓞 ℚ))

end ExactPrice.Offset.Auxiliary

open ExactPrice.Offset ExactPrice.Temperatures
namespace ExactPrice.FiniteSlopes.Secondary

variable {L : Type} {r : Lane (𝓞 ℚ) L}
    (a : Auxiliary.DataOf r) (H : r.Relevant → Height)

def named (i : r.Relevant) := armOf (a.sl i) (a.order i) (H i)

end ExactPrice.FiniteSlopes.Secondary

namespace ExactPrice.Offset.Auxiliary
open ExactPrice.FiniteSlopes.Secondary
variable {L : Type} (r : Lane (𝓞 ℚ) L)

theorem show_label : Shows (label r.b.Z).cols (⊥ : View Plane ↥r.b.Z) := by
  intro z x y
  exact ⟨fun _ => trivial,fun _ _ h => (List.not_mem_nil h).elim⟩

namespace DataOf
variable {r : Lane (𝓞 ℚ) L} (a : DataOf r) (H : r.Relevant → Height)

theorem correct (l : r.b.Z) (i : I r) :
    poly (factors r.b.Z (named a H) l i) = (C r).tap i l := by
  rcases i with e | ⟨j,k | ⟨y,k⟩⟩
  · exact Empty.elim e
  · change MvPolynomial.C ((l.val.val.num : 𝓞 ℚ)) -
      MvPolynomial.X (.inr ⟨j,none⟩ : X r) - MvPolynomial.X (.inr ⟨j,some ()⟩ : X r) =
      (Signal.rename (Sum.inl : Empty → X r) (Signal.C (Subtype.val : r.b.Z → 𝓞 ℚ)) -
        ∑ y : Option Unit, Signal.var (.inr ⟨j,y⟩ : X r) : Signal (𝓞 ℚ) r.b.Z (X r)) l
    have h : ((l.val.val.num : 𝓞 ℚ)) = l.val := Rat.integerIndex.symm_apply_apply _
    rw [h,Fintype.sum_option,Fintype.sum_unique]
    change _ = MvPolynomial.rename (Sum.inl : Empty → X r) (MvPolynomial.C l.val) -
      (MvPolynomial.X (.inr ⟨j,none⟩ : X r) + MvPolynomial.X (.inr ⟨j,some ()⟩ : X r))
    rw [MvPolynomial.rename_C,sub_add_eq_sub_sub]
  · rfl

theorem fits (hs : r.s = finalSite) (t : ℝ) : SectorSchema.Raw.Fits (C r) t (raw r.b.Z (named a H)) := by
  refine ⟨Shows.center (d:=label r.b.Z) (show_label r),a.correct H,fun x => ?_,fun y => ?_⟩
  · change ExactSites.point (Sites.horizontal ((raw r.b.Z (named a H)).row x)) = _
    rw [Sites.horizontal_eq]
    rcases x with e|⟨j,_|y⟩
    · exact e.elim
    · change ((1/100:ℚ):ℝ) • axis = r.s
      rw [hs,finalSite]
      norm_num
    · exact congrArg (· • axis) (a.sl j).row_eq
  · change ExactSites.point (Sites.horizontal ((raw r.b.Z (named a H)).tap y)) = _
    rw [Sites.horizontal_eq]
    rcases y with e|⟨j,k|⟨_|u,k⟩⟩
    · exact e.elim
    · exact congrArg (· • axis) ((a.sl j).head_eq k)
    · exact Empty.elim k
    · exact congrArg (· • axis) ((a.sl j).side_eq k)

end DataOf
end ExactPrice.Offset.Auxiliary
end
