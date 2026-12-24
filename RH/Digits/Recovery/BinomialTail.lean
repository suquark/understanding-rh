module
public import RH.Digits.Recovery.BinomialExtra
import RH.Geometry.Width.Axis

/-! One extra tap serves every bit of an output. Its charge above the
reference is at most b/σ, independently of the number of bits. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical RealInnerProductSpace

namespace UniformDigits.BinomialRead

def centre (b : ℝ) : Mask where
  Y := Empty
  I := Unit
  J _ := Empty
  row := Empty.elim
  head _ := ⟨0,b⟩
  side _ i := i.elim
  head_lt _ y := y.elim
  side_lt y := y.elim

lemma centre_profile (b : ℝ) : (centre b).profile = (⟨0,b⟩:Pair).pl := by
  apply le_antisymm
  · exact (centre b).profile_le_head.trans (finSup_le fun _ => le_rfl)
  · apply le_finInf
    rintro (_|i)
    · exact (centre b).head_le ()
    exact Empty.elim i

def witness (A B : Line) : PL := B.pair.pl ⊔ (0 ⊓ A.pair.pl)

lemma witness_apply (A B : Line) (P : Plane) :
    witness A B P = max (B (P 0)) (min 0 (A (P 0))) := by simp [witness]

lemma centre_apply (b : ℝ) (P : Plane) : (centre b).profile P = b := by
  rw [centre_profile]
  simp

lemma gap {A B : Line} {σ b : ℝ} (hs : 0 < σ) (hb : b < B σ) (hn : B.a ≤ 0) :
    (centre b).profile 0 < witness A B 0 := by
  rw [centre_apply,witness_apply]
  exact (hb.trans_le (Line.anti hn (show (0:Plane) 0 ≤ σ from hs.le))).trans_le (le_max_left ..)

lemma toll {A B : Line} {σ b t : ℝ} (ht : 0 < t) (hs : 0 < σ) (hp : 0 ≤ b)
    (ha : 0 ≤ A.a) (hn : B.a ≤ 0) (hsA : 0 ≤ A σ) (hsB : b ≤ B σ) :
    quote t ((centre b).profile - witness A B)⁺ ≤ b/σ := by
  refine (BoseInsertion.Setup.quote_cut ht norm_axis hs hp ?_ ?_).bound (div_nonneg hp hs.le)
  · intro P h
    rw [axis_inner] at h
    rw [posPart_def,PL.sup_apply,PL.sub_apply,centre_apply,witness_apply]
    exact max_le (sub_nonpos.mpr ((hsB.trans (Line.anti hn h)).trans (le_max_left ..))) le_rfl
  · intro P
    rw [posPart_def,PL.sup_apply,PL.sub_apply,centre_apply,witness_apply]
    refine max_le (sub_le_self _ ?_) hp
    rcases le_total (P 0) σ with h|h
    · exact ((hp.trans hsB).trans (Line.anti hn h)).trans (le_max_left ..)
    exact (le_min le_rfl (hsA.trans (Line.mono ha h))).trans (le_max_right ..)

variable {L X : Type} {U : Bose ℚ L X} {z : L → ℤ} {Y : Signal ℚ L X}

lemma old_read {A B : Line} (head : U.Taps (intSig z - Y) A.pair)
    (tail : U.Taps Y B.pair) : U.Read Y (witness A B) := by
  have c : U.Read (intSig z) 0 := by
    rw [←Pair.pl_zero]
    exact .tap (.center _)
  have d := c.sub (.tap head)
  rw [sub_sub_cancel] at d
  exact (Bose.Read.tap tail).sup d

variable {β : Type} [Fintype β]

lemma centre_tap (b : ℝ) (y : β → Signal ℚ L X) (j : β) :
    (U.masks (fun _ => centre b) y).Taps (Signal.rename Sum.inl (y j)) ⟨0,b⟩ := by
  have h := (U.applied_masks (fun _ => centre b) y j).head ()
  let : IsEmpty (centre b).Y := inferInstanceAs (IsEmpty Empty)
  rw [Mask.share_none,Fintype.sum_empty,sub_zero] at h
  exact h

end UniformDigits.BinomialRead
end
