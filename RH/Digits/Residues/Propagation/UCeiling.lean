module
public import RH.Digits.Residues.Propagation.UEmpty
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Masks.Approx
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
variable {X α β : Type} [Finite X] [Finite α] [Finite β]
    (T : Bose (ZMod q) E X) (M : α → Mask) (x : α → Signal (ZMod q) E X)
    (ht : 0 < t)
include ht

lemma charged (g : α → PL)
    (read : ∀ i, T.Read (x i) (g i)) (gap : ∀ i, (M i).profile 0 < g i 0) :
    measured (meter J t E) T M x t ≤ (meter J t E).run T +
      value G (∑ᶠ i, quote t ((M i).profile - g i)⁺) := by
  have high := family_upper (meter J t E) T M x (t:=t)
    (fun i => quote t ((M i).profile - g i)⁺)
    (fun U _ emb i => by simpa only [value_add,add_assoc] using upper J U _ (emb.read (read i)) (gap i) ht)
  refine (add_le_add_left high _).trans_eq ?_
  rw [add_assoc,←value_add,add_right_comm _ _ (-bill M t),add_neg_cancel,zero_add]

/-- One common mask suffices for the whole family. A repeated request
may use any of the identical readings of its signal. -/
lemma by_band {κ : Type} [Finite κ] (z : κ → Signal (ZMod q) E X) (g d : PL)
    (gap : d 0 < g 0) (read : ∀ j, T.Read (z j) g)
    (hr : ∀ i, (∃ v, T.Read (x i) v ∧ (M i).profile 0 < v 0 ∧ (M i).profile ≤ v) ∨
      (∃ j, x i = z j ∧ (M i).profile ≤ d)) :
    measured (meter J t E) T M x t ≤ (meter J t E).run T +
      value G (Nat.card κ * quote t (d - g)⁺) := by
  obtain ⟨N,lo,small,hi,same⟩ := Mask.cover_gap gap
  let m : κ → Mask := fun _ => N
  refine (family_dom (meter J t E) T M x m z (downward J ht) (free J ht) ?_).trans ?_
  · intro i
    rcases hr i with ⟨v,r,a,b⟩ | ⟨j,e,b⟩
    · exact ⟨_,(T.embeds_masks m z).read r,a,b⟩
    · rw [e]
      exact ⟨_,T.read_masks m z j, (b 0).trans_lt small,b.trans lo⟩
  let := Fintype.ofFinite κ
  simpa only [m,finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,
    Nat.card_eq_fintype_card,nsmul_eq_mul,same] using
    charged J T m z ht (fun _ => g) read (fun _ => hi)

lemma compare (N : β → Mask) (y : β → Signal (ZMod q) E X) {d : ℝ}
    (paid : measured (meter J t E) (T.masks N y) M (fun i => Signal.rename Sum.inl (x i)) t ≤
      (meter J t E).run (T.masks N y) + value G d) :
    measured (meter J t E) T M x t ≤ measured (meter J t E) T N y t + value G d := by
  have cmp := (family_add (meter J t E) T M x N y (downward J ht)).trans paid
  apply cancel_value (d:=bill N t)
  conv_rhs =>
    rw [add_right_comm]
    lhs; rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero]
  exact cmp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
