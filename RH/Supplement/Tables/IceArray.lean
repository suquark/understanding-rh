module
public import RH.Supplement.Residues.LiftRational
public import RH.Geometry.Width.WidthBounds
import Mathlib.Tactic.Linarith

/-! A frame fixes positions and colors. Coefficients are supplied as
integers and added before reduction. The zero array is assigned the
same auxiliary score zero as in the binary mirror estimate. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

namespace Add

variable {p : ℕ} [Fact p.Prime] (c : RawCode)

def points := if (RationalRead.support c).Nonempty then RationalRead.support c else {0}

theorem points_ok : (points c).Nonempty ∧ RationalRead.support c ⊆ points c := by
  unfold points
  split
  · exact ⟨by assumption,Finset.Subset.refl _⟩
  · rename_i h
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨Finset.singleton_nonempty _,Finset.empty_subset _⟩

def cost (d : ℕ) : Amount :=
  (Amount.ofNat 2).scale (RationalWidth.enclose (points c) d).2

theorem cost_spec (d : ℕ) :
    Flat.width (RationalRead.sites (points c)) * Real.log 2 ≤ (cost c d).val ∧
    (cost c d).val < Flat.width (RationalRead.sites (points c)) * Real.log 2 +
      1 / ((d:ℝ) + 1) * Real.log 2 := by
  obtain ⟨lo,hi,small⟩ := RationalWidth.enclose_spec (points c) d
  rw [cost,Amount.val_scale,Amount.val_nat,Nat.cast_ofNat]
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨mul_le_mul_of_nonneg_right hi pos.le,?_⟩
  rw [←add_mul]
  apply mul_lt_mul_of_pos_right _ pos
  have t : ((RationalWidth.enclose (points c) d).2:ℝ) -
      (RationalWidth.enclose (points c) d).1 < 1 / ((d:ℝ)+1) := by
        simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
          using (Rat.cast_lt (K:=ℝ)).mpr small
  unfold RationalRead.sites
  linarith only [t,lo]

def record (a : Fin c.n → ℤ) : RawCode := {c with coeff := fun i => a i}

def reduce (p : ℕ) (a : Fin c.n → ℤ) : Fin c.n → ZMod p := fun i => a i

omit [Fact p.Prime] in
theorem reduced (a : Fin c.n → ℤ) : modEntries p (record c a) = reduce c p a := by
  funext i
  simp [modEntries,record,reduce]

def posting (a : Fin c.n → ℤ) (h : reduce c p a ≠ 0) : Lift p where
  code := record c a
  integral := by
    rw [integerTarget,Bool.and_eq_true,live_iff (RingEquiv.refl ℚ),decide_eq_true_eq]
    refine ⟨Function.ne_iff.mpr ?_,by simp [record]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine ⟨i,?_⟩
    have ha : a i ≠ 0 := fun z => hi (by simp [reduce,z])
    change (a i:ℚ) ≠ 0
    exact_mod_cast ha
  live := by rwa [reduced]

def line (p : ℕ) [Fact p.Prime] (a : Fin c.n → ℤ) : Lin (Reading ⊕ Lift p) :=
  if h : reduce c p a ≠ 0 then value (posting c a h) else .zero

theorem name (a : Fin c.n → ℤ) (h : reduce c p a ≠ 0) :
    (posting c a h).name = Live.of (c.layout.map Survey.site) (reduce c p a) h := by
  apply Subtype.ext
  change (Raw.of (c.layout.map Survey.site)
    (modEntries p (record c a))).obj = _
  rw [reduced]
  rfl

variable {Ω : Type*} {G : Filter Ω} (J : Ice G (ZMod p))

noncomputable def amount (z : Ω) (t : Fin c.n → ZMod p) :=
  if h : t ≠ 0 then J.val z (Live.of (c.layout.map Survey.site) t h) else 0

theorem evaluated (z : Ω) (x : Reading → ℝ) (a : Fin c.n → ℤ) :
    (line c p a).eval (Sum.elim x (J.val z ∘ Lift.name)) =
      amount c J z (reduce c p a) := by
  unfold line amount
  split
  · rename_i h
    change J.val z (posting c a h).name = _
    rw [name]
  · exact Lin.eval_zero _

end Add
end ExactPrice.Residue.Room
end
