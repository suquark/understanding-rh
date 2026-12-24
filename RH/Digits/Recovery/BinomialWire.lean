module
public import RH.Digits.Recovery.BinomialTaps
public import RH.Geometry.Sharing.Models.PaperLaw
public import RH.Bounds.PrimePowers.Schedule.SectorBalance
public import RH.Coefficients.Payments.SectorGroup
public import RH.Bounds.PrimePowers.Readout.TwoFacets
public import RH.Coefficients.Weights.FireShift
public import RH.Coefficients.Weights.FireAffine
public import RH.Coefficients.Wires.HeatBase
public import RH.Coefficients.Bose.ShiftBasic
public import RH.Coefficients.Wires.FireWire
public import RH.Coefficients.Masks.Embedding

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Bose Bose.Paper Panel Activation Thermal.Witness
open scoped Classical

namespace UniformDigits.BinomialRead

/-- A reference wire, with no additional facets. -/
structure SingleWire (M : Mask) (a b : Pair) : Prop where
  single : Nonempty (Unique M.Y)
  head : ∀ i, M.head i = a
  row : ∀ y, M.row y = b
  side : ∀ y, IsEmpty (M.J y)

variable {L X : Type} {T : Bose ℚ L X} {M : Mask} {z : Signal ℚ L X}

/-- The two local changes of basis add G to the tap and H to the
row. With the sign convention z−Y, their difference is the new label. -/
def Translation (T : Bose ℚ L X) (M : Mask) (z : Signal ℚ L X) : Prop :=
  ∃ a b, SingleWire M a b ∧ ∃ G H, T.Taps G a ∧ T.Taps H b ∧ G - H = z

lemma Translation.rename {Y : Type} {U : Bose ℚ L Y} {f : X → Y}
    (h : Translation T M z) (e : T.Embeds U f) :
    Translation U M (Signal.rename f z) := by
  obtain ⟨a,b,w,G,H,hG,hH,rfl⟩ := h
  exact ⟨a,b,w,_,_,e.taps hG,e.taps hH,(map_sub _ _ _).symm⟩

abbrev joined {R : Type} [CommRing R] (T : Bose R L X) (a b : Pair) :=
  (T.addRows (fun _ : Unit => b)).addTaps (fun _ : Unit => a)
    (fun _ => Signal.var (.inr ()))


variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

lemma SingleWire.lt {a b : Pair} (w : SingleWire M a b) : a.b < b.b := by
  obtain ⟨j⟩ := M.nonemptyI
  obtain ⟨hu⟩ := w.single
  rw [←w.head j,←w.row hu.default]
  exact M.head_lt j hu.default

lemma SingleWire.reference {a b : Pair} (w : SingleWire M a b) {t : ℝ} (ht : 0<t) :
    M.dummy t = wireQuote t (a-b) := by
  obtain ⟨uni⟩ := w.single
  have eq := ExactAmounts.two_facets M b a uni.default w.row w.head w.side
  have hf := M.flat_dummyProfile
  rw [eq] at hf
  rw [Mask.dummy,eq,ExactAmounts.single ht (show (a-b).b<0 from sub_neg.mpr w.lt) hf]

variable {R : Type} [CommRing R] (ι : R →+* K) {a b : Pair} {t : ℝ}

lemma one_wire (ht : 0 < t) (h : a.b < b.b) :
    (model (fun _ : Unit => b) (fun _ : Unit => a) (fun _ _ => (1:R))).fire
      (TrivialFamily.column Z) ι t = value (plus Z) (wireQuote t (a-b)) := by
  let P := TrivialFamily.column Z
  rw [fire_model_wire_rows P ι (trivAV_ultra _) _ P.variableWire ht b a h]
  refine Panel.eq_reindex (Equiv.refl Unit) (fun _ => Eventually.of_forall fun r => ?_)
  change Graded.Word.wireValue (dist 0 (a.site-b.site)) _ = _
  rw [dist_zero_left]
  rfl

lemma joined_price [Finite L] [Finite X] (T : Bose R L X) (ht : 0<t) (h : a.b < b.b) :
    (joined T a b).fire (TrivialFamily.column Z) ι t =
    T.fire (TrivialFamily.column Z) ι t + value (plus Z) (wireQuote t (a-b)) := by
  have independent := fire_add_model (TrivialFamily.column Z) ι (trivAV_ultra _) t T
    (fun _ : Unit => b) (fun _ : Unit => a) (fun _ _ => 1)
  simp only [Signal.lin,Fintype.sum_unique,one_smul] at independent
  exact independent.trans (congrArg (_ + ·) (one_wire Z ι ht h))

private lemma wire_embed {a b : Pair} (w : SingleWire M a b)
    (G H : Signal ℚ L X) (hG : T.Taps G a) :
    ∃ f, (T.mask M (G-H)).Embeds ((joined T a b).shift (fun _ : Unit => H)) f := by
  obtain ⟨uni⟩ := w.single
  let _ := uni
  let U := (joined T a b).shift (fun _ : Unit => H)
  let f : X ⊕ M.Y → X ⊕ Unit := Sum.map id fun _ => ()
  have hf : Function.Injective f := Sum.map_injective.mpr
    ⟨Function.injective_id,fun x y _ => Subsingleton.elim x y⟩
  have emb : T.Embeds U Sum.inl := by
    refine ⟨Sum.inl_injective,le_rfl,fun _ => rfl,fun i => ?_⟩
    rw [← Signal.shift_rename (fun _ : Unit => H)]
    exact Taps.tap (T:=U) (.inl i)
  refine ⟨f,(mask_embeds_iff hf).mpr ⟨emb,?_,?_⟩⟩
  · intro y
    exact (w.row y).symm
  rintro (i | ⟨y,j⟩)
  · change U.Taps (Signal.rename Sum.inl (G-H) -
      ∑ _ : M.Y, Signal.var (Sum.inr ())) (M.head i)
    have head : U.Taps (Signal.var (Sum.inr ()) + Signal.rename Sum.inl H) a := by
      rw [show Signal.var (.inr ()) + Signal.rename Sum.inl H =
        Signal.shift (fun _ : Unit => H) (Signal.var (.inr ())) from
        (Signal.shift_var (fun _ : Unit => H) (.inr ())).symm]
      exact Taps.tap (T:=U) (.inr ())
    rw [Fintype.sum_unique,map_sub,w.head]
    convert (emb.taps hG).add head.neg using 1
    abel
  exact ((w.side y).false j).elim

variable (i : ℚ →+* K) [Finite L] [Finite X]

theorem Translation.reader (h : Translation T M z) {t : ℝ} (ht : 0 < t) :
    (T.mask M z).reader t Z i ≤ T.reader t Z i + value (plus Z) (M.dummy t) := by
  obtain ⟨a,b,w,G,H,hG,hH,rfl⟩ := h
  obtain ⟨f,embed⟩ := wire_embed w G H hG
  let P := TrivialFamily.column Z
  have hu : (joined T a b).Taps (Signal.rename Sum.inl H) b :=
    ((T.embeds_addRows _).trans (embeds_addTaps ..)).taps hH
  rw [reader_fire,reader_fire]
  refine (fire_mono P i (trivAV_ultra _) (fun y => trivAV_le_one (i y)) ht embed).trans ?_
  refine (fire_shift P i (trivAV_ultra _) (fun y => trivAV_le_one (i y))
    (joined T a b) (fun _ => H) ht (fun _ => hu)).trans ?_
  rw [w.reference ht]
  exact (joined_price Z i T ht w.lt).le

end UniformDigits.BinomialRead
end
