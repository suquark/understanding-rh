module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.JPose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open Certified.Kit.LocalSheet
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {X : I → Plane}
namespace Family
variable (r : Family G v (id : Plane → Plane))
variable {J Y : Type} [Finite Y]

abbrev real (L : Layout Plane Y) (T : Y → K) (u : Ω) := (read (r.val u) L T).unbotD 0

lemma on_id (L : Layout Plane Y) (T : Y → K) (u : Ω) :
    r.money L T u = r.real L T u := by simp [money,real]

lemma on_live (L : Layout Plane Y) (T : Y → K) (ne : T ≠ 0) (u : Ω) :
    r.real L T u = r.val u (Live.of L T ne) := by simp [real,read_of L ne]

lemma between (cal : r.Calibrated) (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) (p q z : J → Plane)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : ∀ i, Pose.Between dist (p i) (q i) (z i) t)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in G, r.real (L.map z) T w ≤
      (1-t)*r.real (L.map p) T w + t*r.real (L.map q) T w + ε := by
  let s := L.finite_supp.toFinset
  let E := insert 0 (s.image p ∪ s.image q ∪ s.image z)
  let base : E := ⟨0,Finset.mem_insert_self ..⟩
  let : Nonempty (↥E) := ⟨base⟩
  let ι : E → Plane := Subtype.val
  let cut (f : J → Plane) (i : J) :=
    if h : i ∈ s ∧ f i ∈ E then (⟨f i,h.2⟩ : E) else base
  have ok (i : J) (hi : i ∈ s) :
      ι (cut p i) = p i ∧ ι (cut q i) = q i ∧ ι (cut z i) = z i := by
    have a : p i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem p hi)))
    have b : q i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem q hi)))
    have c : z i ∈ E := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem z hi))
    simp [ι,cut,hi,a,b,c]
  let t' : Family G v ι := ⟨r.val,r.width,r.length,r.exact,r.bounds,r.channelNear,r.geometry⟩
  have bet (i : J) : Pose.Between (fee ι) (cut p i) (cut q i) (cut z i) t := by
    by_cases hi : i ∈ s
    · obtain ⟨a,b,c⟩ := ok i hi
      simpa only [Pose.Between,fee,a,b,c] using hz i
    simp [Pose.Between,cut,hi,fee]
  have stat (i : J) (hi : i ∉ s) : cut p i = cut z i ∧ cut q i = cut z i := by simp [cut,hi]
  have render (f : J → Plane) (e : ∀ i ∈ s, ι (cut f i) = f i) (w : Ω) :
      t'.money (L.map (cut f)) T w = r.real (L.map f) T w := by
    unfold money
    rw [← Layout.map_comp, L.map_congr (f:=ι ∘ cut f) (g:=f) (fun i hi => e i (L.finite_supp.mem_toFinset.mpr hi))]
  filter_upwards [t'.upper cal ht (cut p) (cut q) (cut z) bet s stat L T ne pos] with w g
  rwa [render p (fun i hi => (ok i hi).1),render q (fun i hi => (ok i hi).2.1),
    render z (fun i hi => (ok i hi).2.2)] at g

lemma convexWithin (L : Layout J Y) (T : Y → K) (ne : T ≠ 0) (p q : J → Plane)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, r.real (L.map ((1-t) • p + t • q)) T w ≤
      (1-t)*r.real (L.map p) T w + t*r.real (L.map q) T w + δ := by
  rcases r.geometry with cal|motion
  case inr =>
    filter_upwards [motion.convex L T ne p q ht hd] with u h
    simpa only [r.on_live _ _ ne] using h
  refine r.between cal L T ne p q _ ht ?_ hd
  intro i
  simp only [Pose.Between,dist_eq_norm,Pi.add_apply,Pi.smul_apply]
  rw [show p i - ((1-t) • p i + t • q i) = t • (p i - q i) by module,
    show (1-t) • p i + t • q i - q i = (1-t) • (p i - q i) by module,
    norm_smul,Real.norm_of_nonneg ht.1,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl,rfl⟩

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
