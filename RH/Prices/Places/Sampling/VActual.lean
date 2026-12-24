-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Places.Family.JHeat
public import RH.Prices.Places.Sampling.VLabel
public import RH.Prices.Places.Extension.PrimeBase
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Probe
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (v : Track K)

def iso (K : Subfield ℂ) [PrimeBase K] : ℚ ≃+* K :=
  RingEquiv.ofBijective (algebraMap ℚ K) ⟨(algebraMap ℚ K).injective,PrimeBase.onto⟩

lemma admitted {a₀ : ℝ} (ha₀ : 0 < a₀) (hv : v.At a₀) (s : Finset Plane) {X : Type} [Finite X] (L : Layout Plane X) (T U : X → K)
    (hs : s.Nonempty) (sub : L.supp ⊆ s) (a : T ≠ 0) (b : U ≠ 0) (ab : T+U ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in series Z, reading v a₀ z (Live.of L (T+U) ab) ≤
      max (reading v a₀ z (Live.of L T a)) (reading v a₀ z (Live.of L U b)) + Flat.width s * log 2 + δ := by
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
  have row : (Layout.shared (Subtype.val : B → Plane) (Fin 2)).supp ⊆ B :=
    (Layout.supp_pi _).trans <| Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property)
  have bound := SmallTests.upper Z (v.current n) rat row (bright B (Fin 2) K)
    (C:=0) (fun i hi => by
      have y : shared B (Fin 2) K i = 1 := by
        unfold shared at hi ⊢
        split
        · rfl
        · next h => exact (hi (ite_eq_right h)).elim
      simp [y])
  filter_upwards [hn,q.filter_mono (plus_le Z),bound.filter_mono (plus_le Z),
    global_nn Z (sharedBit K B)] with u fee h localBit nn
  have k := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) ha₀.le
  rw [mul_add,mul_max_of_nonneg _ _ ha₀.le] at k
  rw [add_assoc]
  rw [add_zero] at localBit
  exact k.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left localBit ha₀.le).trans
    ((paid_hat (hv.le n) nn).trans fee)))

theorem given {a : ℝ} (ha : 0 < a) (hv : v.At a) :
    Window.Ground (series Z) Flat.width
      (Window.Heat.av v.val.isNonarchimedean ha) (reading v a) where
  nn := fun s _ => Width.nonnegative s
  bounded := limited Z v ha hv
  mul x y := by
    filter_upwards [times Z v x y] with u hu
    simp only [reading,hu,mul_add]
  scalar x nx := by
    filter_upwards [unit_rate Z v x nx] with u hu
    rw [reading,hu,Window.Heat.log_av]
  kernel := by
    intro x y k
    obtain ⟨L,M,T,U,ht,hu,f,p,h,e⟩ := k
    filter_upwards [contract Z v (.intro _ _ _ _ ht hu f p
      (fun i => Window.Heat.unheat ha (h i)) e)] with u le
    exact mul_le_mul_of_nonneg_left le ha.le
  label := fun s A _ _ _ _δ h => ceiling_label Z v s A ha hv h
  sum := by
    intro x y z c r δ hd
    obtain ⟨s,hs,L,sub,T,U,a,b,ab⟩ := r
    exact admitted Z v ha hv s L T U hs sub a b ab hd

end Certified.RationalRead.LocalBound.FiniteDemand.Probe
end
