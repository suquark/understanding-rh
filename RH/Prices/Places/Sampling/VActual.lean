module
public import RH.Prices.Places.Sampling.VLabel
public import RH.Prices.Places.Extension.PrimeBase
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (v : Track K)

def iso (K : Subfield ℂ) [PrimeBase K] : ℚ ≃+* K :=
  RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective,PrimeBase.onto⟩

lemma admitted (s : Finset Plane) {X : Type} [Finite X] (L : Layout Plane X) (T U : X → K)
    (hs : s.Nonempty) (sub : L.supp ⊆ s) (a : T ≠ 0) (b : U ≠ 0) (ab : T+U ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, rate v z (Live.of L (T+U) ab) ≤
      max (rate v z (Live.of L T a)) (rate v z (Live.of L U b)) + Flat.width s * log 2 + δ := by
  apply (level Z).mpr
  filter_upwards [(level Z).mp (bit_fee Z s hd)] with n hn
  let B := s.image (stepTo n)
  have rat := chart s n
  have seen (V : X → K) : Obj.map snap (ticket (L.map (stepTo n)) V) =
      ticket (L.map (stepTo n)) V := shown_grid n (ticket L V)
  have aux : Obj.map snap (sharedBit K B) = sharedBit K B := by
    apply on_grid rat
    exact (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property)
  have q := hot Z (v.task n) (v.current n) ⟨B,rat,.binary (L.map (stepTo n)) T U B (hs.image _)
      (Finset.Subset.refl _) (support sub n) a b ab⟩ (by
    simp only [hits,LocalTest.map,seen,aux])
  filter_upwards [hn,q.filter_mono (plus_le Z)] with u fee h
  rw [add_assoc]
  exact (sub_nonpos.mp h).trans (add_le_add_right fee _)

theorem given : Window.Ground (series Z) Flat.width v.val.abv (rate v) where
  nn := fun s _ => Width.nonnegative s
  bounded := limited Z v
  mul := times Z v
  scalar := unit_rate Z v
  kernel := contract Z v
  label := fun s A _ _ _ _δ h => ceiling_label Z v s A h
  sum := by
    intro x y z c r δ hd
    obtain ⟨s,hs,L,sub,T,U,a,b,ab⟩ := r
    exact admitted Z v s L T U hs sub a b ab hd

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
