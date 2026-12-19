module
public import RH.Coefficients.Family.SectorFamilyStep
import RH.Coefficients.Bose.TapPL
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
open PriceDescent.Window (Family)
open LocalData Graded Pressure.Exchange

variable {Ω : Type*} {G : Filter Ω} {R K L : Type} [CommRing R] [Field K]
variable {p : ℕ} {t : ℝ} {P H : AbsoluteValue K ℝ} {D : LocalData R K p}
    [CharZero K] [Fact p.Prime] {X ι : Type} [Finite X] [Finite ι]
open Comparison
variable [Finite L]

theorem back (cold : Family G H (id : Plane → Plane)) (ha : D.Scalar t P H) (hw : IsNonarchimedean H)
    (rad : TapRadius (cold.readout D.φ t hw (L:=L))) :
    (cold.readout D.φ t hw (L:=L)).Back D t := by
  intro X ι _ _ T w z F n i he hs
  let M := fun k => retMask D t (F k) (n k)
  let U := T.masks (fun k : {k // k ≠ i} => M k) (fun k => z k)
  let a := (M i).head ()
  let h := D.edge t + D.edge t
  let b : Pair := ⟨a.site, a.b + h⟩
  let r := (M i).row
  have ba : b.site = (F i).head.site := by
    change (F i).head.site + 0 = _
    simp
  have bb : b.b = (F i).head.b - n i * D.beta + D.edge t := by
    change (F i).head.b + (-(n i * D.beta) - D.edge t) + (D.edge t + D.edge t) = _
    ring
  have ra (y) : (r y).site = ((F i).row y).site := by
    change ((F i).row y).site + 0 = _
    simp
  have rb (y) : (r y).b = ((F i).row y).b - n i * D.beta - D.edge t := by
    change ((F i).row y).b + (-(n i * D.beta) - D.edge t) = _
    ring
  rw [WRead.peel _ _ _ _ _ i a (Equiv.refl Unit) (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← WRead.swap_phase]
  refine (exchange_return (t:=t) cold hw D U b r (Score.shift (D.fraction t * D.owe (n i)) (D.loweredDual (n i) (F i).head))
    (fun y => Score.shift (D.fraction t * D.owe (n i)) (D.loweredDual (n i) ((F i).row y))) _ _ ?_ ?_ ?_ ?_).trans ?_
  · exact ba.trans (D.loweredDual_site _ _).symm
  · exact fun y => (ra y).trans (D.loweredDual_site _ _).symm
  · intro k
    simp only [bb,Score.shift_b,loweredDual,Pair.dual_b,Pair.add_b]
    linear_combination (ha.reduced_range hs k).2
  · intro y k
    simp only [rb,Score.shift_b,loweredDual,Pair.dual_b,Pair.add_b]
    linear_combination (ha.reduced_range hs k).1
  let f (j : Option (F i).Y) := (j.elim (0 : Pair) r).pl
  have ball : ∀ x, ‖x‖ ≤ (F i).radius → b.pl x < finInf f x := by
    intro x hx
    rw [PL.finInf_apply,lt_finInf_iff]
    intro j
    have room := (F i).room x hx j
    have small := (D.edge_small t).2
    cases j with
    | none =>
      change (F i).head x + 1 ≤ (0:Pair) x at room
      change b x < (0:Pair) x
      simp only [Pair.apply_def,ba,bb] at room ⊢
      linarith only [room,small,mul_nonneg (Nat.cast_nonneg (n i)) D.beta_pos.le]
    | some y =>
      change (F i).head x + 1 ≤ (F i).row y x at room
      change b x < r y x
      simp only [Pair.apply_def,ba,bb,ra,rb] at room ⊢
      linarith only [room,small]
  have hz : U.Read (Signal.rename Sum.inl (z i)) 0 :=
    (T.embeds_masks _ _).read he
  have read : (U.addRows r).Read
      (Signal.rename Sum.inl (Signal.rename Sum.inl (z i)) - ∑ y, Signal.var (.inr y))
        (finInf f) := by
    have h₀ : finInf f ≤ 0 := by
      rw [← Pair.pl_zero]
      exact finInf_le f none
    refine (((U.embeds_addRows r).read hz).sub ?_).mono (le_inf h₀ le_rfl)
    apply Read.sum
    exact fun y _ => (Read.tap (.row _)).mono (finInf_le f (some y))
  have back := rad (a := b) read (F i).positive ball
    (add_pos (D.edge_pos ha.pos) (D.edge_pos ha.pos))
    (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w))
  have iden : (⟨b.site,b.b - (D.edge t + D.edge t)⟩ : Pair) = a :=
    Pair.ext rfl (add_sub_cancel_right ..)
  rw [iden] at back
  exact back.trans (add_le_add_right (value_le
    (mul_le_mul_of_nonneg_right (D.edge_small t).1 (div_nonneg (by norm_num) (F i).positive.le))) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
