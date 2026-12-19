module
public import RH.Digits.Residues.Rules.IndexLaw

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

variable {p : ℕ} [Fact p.Prime] {Ω : Type*} {G : Filter Ω}
  (J : Ice G (ZMod p))

theorem reads_edge (x : Point p) (u : Fin 2 → Grid) (d : ℕ) :
    Reads x (edgePrice p u d) ↔
      let b := RationalOnly.Request.span u d
      let t := x (Diagonal.labelColumn p u 3).name
      (b.1 : ℝ) * Real.log 3 ≤ t ∧ t ≤ (b.2 : ℝ) * Real.log 3 := by
  simp only [Reads,edgePrice,RationalOnly.Request.interval,Test.holds,Test.le_ok,Lin.eval,Lin.log,Amount.val_nat,Nat.cast_ofNat,
    Function.comp_apply,sub_nonpos]

theorem sound_edge (u : Fin 2 → Grid) (d : ℕ) :
    ∀ᶠ z in G, Reads (J.val z) (edgePrice p u d) := by
  filter_upwards [J.channel (Survey.site (u 0)) (Survey.site (u 1)) (Fin 3)] with z hz
  apply (reads_edge _ _ _).mpr
  dsimp only
  rw [Diagonal.identifies_edge _ _ _ (Equiv.refl _),hz,Nat.card_fin,Nat.cast_ofNat]
  obtain ⟨l,h,_⟩ := RationalOnly.Request.span_spec u d
  have nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_right l nn, mul_le_mul_of_nonneg_right h nn⟩

theorem reads_join {c : RawCode} {a b : Fin c.n → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) (x : Point p) :
    Reads x (joinRow p c a b) ↔
      x (column c (a+b) hab).name ≤ max (x (column c a ha).name)
        (x (column c b hb).name) + x (fee p c).name := by
  simp only [Reads,joinRow,dite_eq_left (show a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 from ⟨ha,hb,hab⟩),
    pair_iff,Function.comp_apply,add_zero]

theorem sound_join (c : RawCode) (a b : Fin c.n → ZMod p) :
    ∀ᶠ z in G, Reads (J.val z) (joinRow p c a b) := by
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0
  · obtain ⟨ha,hb,hab⟩ := h
    let s := sites (support c)
    have sum (t : Finset Plane) (ht : t.Nonempty) (sub : s ⊆ t) :
        ∀ᶠ z in G, J.val z (column c (a+b) hab).name ≤
          max (J.val z (column c a ha).name) (J.val z (column c b hb).name) +
          Flat.width t * Real.log 2 := by
      have same (v : Fin c.n → ZMod p) (hv : v ≠ 0) :
          (column c v hv).name = Live.of (c.layout.map Survey.site) v hv :=
        Subtype.ext (column_ok ..)
      simp only [same]
      have fit : (c.layout.map Survey.site).supp ⊆ t :=
        fun _ hi => sub (support_ok (Finset.Subset.refl (support c)) hi)
      exact J.closed.binary _ _ _ _ (fun _ hd =>
        J.exact.sum (.intro t ht _ fit a b ha hb hab) hd)
    rcases s.eq_empty_or_nonempty with he|hs
    · filter_upwards [sum {0} (Finset.singleton_nonempty _) (by simp [he]),
        J.nn (fee p c).name] with z bound nn
      rw [show Flat.width {(0:Plane)} = 0 by simpa using Flat.Cap.width_pair 0 0,
        zero_mul,add_zero] at bound
      exact (reads_join ha hb hab _).mpr (bound.trans (le_add_of_nonneg_right nn))
    filter_upwards [sum s hs (Finset.Subset.refl _),J.exact_header (Fin 2) s hs] with z bound eq
    apply (reads_join ha hb hab _).mpr
    rw [fee_ok,eq,Nat.card_fin,Nat.cast_ofNat]
    exact bound
  rw [joinRow,dite_eq_right h]
  exact Eventually.of_forall fun _ => trivial

end ExactPrice.Residue.Room.Length
end
