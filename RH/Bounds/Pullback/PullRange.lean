module
public import RH.Bounds.Pullback.PullTarget
public import RH.Digits.Comparison.Gain

/-! The catalyst at depth 1/100 uses the number of distinct residues
of a given list of integers. This also works when the list contains
repetitions, or when the residue map identifies distinct integers. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open NumberField Real
variable (p : ℕ) [Fact p.Prime]

def residueSet (l : List ℤ) : Finset (ZMod p) :=
  (List.map (fun k : ℤ => (k : ZMod p)) l).toFinset

def reserve (l : List ℤ) (r : ℚ) : Formula :=
  fixed ((Estimate.fixed ((Amount.ofNat (residueSet p l).card).scale (1/100))).sub
    (Estimate.rational r))

variable {X : Type} (l : Labels X) (v : X → 𝓞 ℚ)
  (ρ : 𝓞 ℚ →+* ZMod p)

theorem counts :
    (residueSet p (List.map (fun x => (v x).val.num) l.all)).card =
       Nat.card (Set.range fun x => ρ (v x)) := by
  have cast (x : X) : ((v x).val.num : ZMod p) = ρ (v x) := by
    have eq : (((v x).val.num : 𝓞 ℚ)) = v x := Rat.integerIndex.symm_apply_apply _
    exact (map_intCast ρ _).symm.trans (congrArg ρ eq)
  have same : (↑(residueSet p (List.map (fun x => (v x).val.num) l.all)) : Set (ZMod p)) =
      Set.range fun x => ρ (v x) := by
    ext y
    rw [Finset.mem_coe,residueSet,List.mem_toFinset,List.map_map,List.mem_map]
    exact ⟨fun ⟨x,_,h⟩ => ⟨x,(cast x).symm.trans h⟩,
      fun ⟨x,h⟩ => ⟨x,l.cover _,(cast x).trans h⟩⟩
  rw [← same,Nat.card_eq_fintype_card]
  exact (Fintype.card_coe _).symm

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)
theorem reserve_ok {s : Plane} (h : s = finalSite) (r : ℚ) :
    Quotes w (reserve p (List.map (fun x => (v x).val.num) l.all) r)
      (fun _ => ‖s‖ * log (Nat.card (Set.range fun x => ρ (v x))) + -(r:ℝ)) := by
  have hn : ‖s‖ = 1 / 100 := by
    rw [h,finalSite,norm_smul,norm_axis,mul_one,Real.norm_of_nonneg (by norm_num)]
  apply fixed_ok
  refine Estimate.Gets.sub ?_ (Estimate.gets_rational r)
  have g := Estimate.gets_fixed ((Amount.ofNat
    (residueSet p (List.map (fun x => (v x).val.num) l.all)).card).scale (1/100))
  simpa only [Amount.val_scale,Amount.val_nat,counts p l v ρ,hn,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using g

end ExactPrice.Pullback
end
