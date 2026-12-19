module
public import RH.Coefficients.Family.SectorFamily

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable (F : Readout G R L)
attribute [local implicit_reducible] addRows addTaps mask masks
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose R L X) (M : α → Mask) (x : α → Signal R L X)
    (N : β → Mask) (y : β → Signal R L X)

variable {t : ℝ}

theorem family_free (free : Free F t)
    (read : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    measured F T M x t ≤ F.run T := by
  have high := family_upper F T M x (t:=t) (fun _ => 0) (by
    intro Y _ U e emb i
    obtain ⟨g,r,h,m⟩ := read i
    rw [add_zero]
    exact free _ _ (emb.read r) h m)
  rw [finsum_zero,add_zero] at high
  exact (add_le_add_left high (value G (-bill M t))).trans_eq (by
    rw [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero])

theorem family_add (lo : Lower F t) :
    measured F T M x t + value G (bill N t) ≤
      measured F (T.masks N y) M (fun i => Signal.rename Sum.inl (x i)) t := by
  have step := family_lower F (T.masks M x) N (fun i => Signal.rename Sum.inl (y i)) lo
  rw [Readout.swap] at step
  rw [measured,measured,add_right_comm]
  exact add_le_add_left step _

theorem family_dom (lo : Lower F t) (free : Free F t)
    (read : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    measured F T M x t ≤ measured F T N y t := by
  have cmp := (family_add F T M x N y lo).trans (family_free F _ _ _ free read)
  apply cancel_value (d:=bill N t)
  conv_rhs => rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero]
  exact cmp

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (j : R →+* K) [Finite L]

theorem Upper.free (hi : Upper Z j t L) : Free (coldReadout Z j t (L:=L)) t := by
  intro Y _ U A z g h gap le
  have upper := hi U A h gap
  rw [posPart_eq_zero.mpr (sub_nonpos.mpr le)] at upper
  have hz : quote t 0 ≤ 0 :=
    (Paid.diff .zero .zero (by rw [add_zero]) (by norm_num)).bound le_rfl
  exact upper.trans (add_le_add_right (value_le (add_le_of_nonpos_right hz)) _)

theorem Upper.family (hi : Upper Z j t L) (g : α → PL)
    (read : ∀ i, T.Read (x i) (g i)) (gap : ∀ i, (M i).profile 0 < g i 0) :
    measured (coldReadout Z j t) T M x t ≤
      T.reader t Z j + value (plus Z) (∑ᶠ i, quote t ((M i).profile - g i)⁺) := by
  have high := family_upper (coldReadout Z j t) T M x (t:=t)
    (fun i => quote t ((M i).profile - g i)⁺)
    (fun U _ emb i => hi U _ (emb.read (read i)) (gap i))
  refine (add_le_add_left high _).trans_eq ?_
  rw [add_assoc,←value_add,add_right_comm _ _ (-bill M t),add_neg_cancel,zero_add]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
