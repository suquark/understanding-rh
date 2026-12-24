import RH.Digits.Recovery.BinomialWire
import RH.Coefficients.Weights.FireModel
import RH.Bounds.PrimePowers.Sector.SectorCover

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness BoseInsertion
open scoped Classical

namespace UniformDigits.BinomialRead
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)
    {R : Type} [CommRing R] (ι : R →+* K) {L X : Type} [Finite L] [Finite X]

/-- Add a power at a when its value is available at b. The empty
old list in scalar_increment leaves a single shared index. -/
theorem send {T : Bose R L X} {a b : Pair} {t : ℝ}
    {z : Signal R L X} (ht : 0<t) (h : a.b < b.b) (hz : T.Taps z b) :
    (T.addTap a z).fire (TrivialFamily.column Z) ι t ≤
      T.fire (TrivialFamily.column Z) ι t + value (plus Z) (wireQuote t (a-b)) := by
  let S : Cook R K (plus Z) (trivAV K) := ⟨TrivialFamily.column Z,ι,trivAV_ultra _,fun _ =>
    trivAV_le_one _,t,ht⟩
  let F : Empty → Pair := Empty.elim
  let p (_ : Unit) := a
  have h1 := S.scalar_increment b F p T z hz (fun j => j.elim)
  have h2 : S.scalar b (Sum.elim F p) ≤ S.scalar b p := by
    refine S.cost_mono_reindex ?_
    rintro (e|j)
    · exact e.elim
    exact ⟨j,rfl,rfl⟩
  refine (le_add_of_nonneg_right (S.scalar_nonneg b F)).trans (h1.trans ?_)
  exact add_le_add le_rfl (h2.trans_eq (one_wire Z ι ht h))

/-- O holds x. The first wire supplies the row degree at O. Subtract
its variable from x there, then send the power to the other endpoint. -/
theorem generate (T : Bose R L X) {M : Mask} {a b : Pair} {t : ℝ}
    (w : SingleWire M a b) (ha : a.b < 0) (hb : 0 < b.b)
    (z : L → R) (ht : 0<t) :
    (T.mask M (Signal.C z)).reader t Z ι ≤ T.reader t Z ι +
      value (plus Z) (wireQuote t a + wireQuote t (-b)) := by
  let U := joined T 0 b
  let y : Signal R L (X ⊕ Unit) := Signal.C z - Signal.var (.inr ())
  have hy : U.Taps y 0 := (Taps.center z).sub (Taps.tap (T:=U) (.inr ()))
  let W := U.addTap a y
  let f : X ⊕ M.Y → X ⊕ Unit := Sum.map id fun _ => ()
  obtain ⟨uni⟩ := w.single
  let _ := uni
  have hf : Function.Injective f := Sum.map_injective.mpr
    ⟨Function.injective_id,fun x y _ => Subsingleton.elim x y⟩
  have he : (T.mask M (Signal.C z)).Embeds W f := by
    rw [mask_embeds_iff hf]
    refine ⟨⟨Sum.inl_injective,le_rfl,fun _ => rfl,?_⟩,fun k => (w.row k).symm,?_⟩
    · intro j; exact Taps.tap (T:=W) (.inl (.inl j))
    rintro (i | ⟨k,r⟩)
    · change W.Taps (Signal.rename Sum.inl (Signal.C z) -
        ∑ _ : M.Y, Signal.var (Sum.inr ())) (M.head i)
      rw [Fintype.sum_unique,Signal.rename_C,w.head]
      exact Taps.tap (T:=W) (.inr ())
    exact ((w.side k).false r).elim
  rw [reader_fire,reader_fire]
  refine (fire_mono (TrivialFamily.column Z) ι (trivAV_ultra _) (fun _ => trivAV_le_one _) ht he).trans ?_
  have step := send Z ι (T:=U) (a:=a) (b:=0) ht ha hy
  have cost := joined_price Z ι T (a:=0) (b:=b) ht hb
  rw [zero_sub] at cost
  rw [sub_zero] at step
  exact step.trans_eq (by rw [show U.fire (TrivialFamily.column Z) ι t = _ from cost,
    add_assoc,←value_add,add_comm (wireQuote t (-b))])

end UniformDigits.BinomialRead
end
