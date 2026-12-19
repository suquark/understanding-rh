module
public import RH.Bounds.Lower.DemandReadGroup
public import RH.Bounds.Cold.PairedConvex
import all RH.Digits.Labels.Baseline
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

open Read Profile
variable (A : Type) [AddCommGroup A] [Finite A]
variable {ι κ : Type} [Finite ι] [Finite κ]

open scoped Pointwise
variable [Nonempty ι]

def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z

lemma span_shift (z x : Finset Plane) :
    span (shift z x) = span x + span z := by
  simp [shift, span_add]

lemma mask_shift (s : ι → Finset Plane) (z : Finset Plane) :
    mask (shift z ∘ s) = mask s + span z := by
  ext a
  exact mask_transform_apply s _ a (· + span z a) (fun _ _ h => add_le_add_left h _)
    (by simp [span_shift])

lemma baseline_mid_le (s : ι → Finset Plane) (z : Finset Plane) :
    ∀ᶠ u in G, J.baseline A (scaleSites (shift z ∘ s) (1/2)) u ≤
      (1/2) * J.baseline A s u + (1/2) * J.baseline A (fun _ : ι => z) u := by
  let pairs (i : ι) := insert 0 (s i) ×ˢ insert 0 z
  let V : View (Plane × Plane) (Shares ι (fun _ : Unit => (0 : A))) :=
    View.join (fun i => View.copies (pairs i) (fun a => a.part i))
  have move (f : Plane × Plane → Plane) (t : ι → Finset Plane)
      (h : ∀ r : Plane, r ≠ 0 → ∀ i, r ∈ (pairs i).image f ↔ r ∈ t i) :
      ∀ᶠ u in G, J.baseline A t u = J.center (V.map f) u := by
    apply J.center_congr id Function.surjective_id
    apply View.center_ext
    intro r hr a b
    simp [V, View.map_join, View.map_copies, h r hr, hr]
  have half : (0 : ℝ) ≤ 1/2 := by norm_num
  have mix := J.join_mix (⊥ : View Plane (Shares ι (fun _ : Unit => (0 : A)))).center
    V Prod.fst Prod.snd 1 half half (by norm_num)
  simp only [← View.center_sup_left,bot_sup_eq,← smul_add] at mix
  have mid (i : ι) :
      (pairs i).image ((1/2:ℝ) • (Prod.fst + Prod.snd : Plane × Plane → Plane)) =
        scaleSites (shift z ∘ s) (1/2) i := by
    change ((pairs i).image (((1/2:ℝ) • ·) ∘ (Prod.fst + Prod.snd))) = _
    rw [← Finset.image_image]
    simp [pairs,Pi.add_def,Finset.image_add_product,shift,scaleSites]
  filter_upwards [move Prod.fst s (by simp +contextual [pairs, Finset.product_image_fst]),
    move Prod.snd (fun _ => z) (by simp +contextual [pairs, Finset.product_image_snd]),
    move ((1/2:ℝ) • (Prod.fst + Prod.snd)) (scaleSites (shift z ∘ s) (1/2))
      (by simp only [mid,forall_const,implies_true]),mix] with u l r b c
  rw [l,r,b]
  exact c

lemma freshCost_mid_ge (s : ι → Finset Plane) (z : Finset Plane)
    (hc : ∀ᶠ u in G, J.freshCost A (fun _ : ι => z) u = value A (span z)) :
    ∀ᶠ u in G, (1/2)*(J.freshCost A s u + value A (span z)) ≤
      J.freshCost A (scaleSites (shift z ∘ s) (1/2)) u := by
  cases nonempty_fintype ι
  let t := fun _ : ι => z
  have half : (0 : ℝ) ≤ 1/2 := by norm_num
  have totals : total A (scaleSites (shift z ∘ s) (1/2)) =
      (1/2)*(total A s + total A t) := by
    simp only [total,t,scaleSites,span_image_smul _ half,value_scale _ _ half,
      Function.comp_apply,span_shift,value_add,finsum_eq_sum_of_fintype,← Finset.mul_sum,
      Finset.sum_add_distrib]
  filter_upwards [hc,J.freshCost_eq A s,J.freshCost_eq A t,
    J.freshCost_eq A (scaleSites (shift z ∘ s) (1/2)),J.baseline_mid_le A s z] with u ez a b c d
  change J.freshCost A t u = value A (span z) at ez
  rw [← ez,a,b,c,totals]
  unfold t
  linarith only [d]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
