module
public import RH.Prices.Places.Family.JRay
import Mathlib.Tactic.Linarith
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

lemma leg {A : Type} [Finite A] [Nonempty A] (L : Layout Plane Y) (T : A × Y → K)
    (ne : T ≠ 0) (a b : Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, |r.real ((atom a A).prod L) T w - r.real ((atom b A).prod L) T w| ≤
      dist a b * log (Nat.card A) + δ := by
  let := Fintype.ofFinite A
  filter_upwards [r.via L T ne a b hd, r.via L T ne b a hd] with u h k
  simp only [r.on_id,fee,id_eq,dist_comm b a] at h k
  rw [abs_le]
  constructor <;> linarith only [k,h]

lemma moved (L : Layout J Y) (T : Y → K) (ne : T ≠ 0)
    (f g : J → Plane) (i : J) (h : ∀ j ≠ i, f j = g j)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, |r.real (L.map f) T w - r.real (L.map g) T w| ≤
      dist (f i) (g i) * log (Nat.card (L.Leg i)) + δ := by
  have : Nonempty Y := ⟨(Function.ne_iff.mp ne).choose⟩
  obtain ⟨A,Y',_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
  rw [hA,hL]
  have hfg : R.map f = R.map g := R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
  have nz : T ∘ e.symm ≠ 0 := fun eq => ne (by funext i; simpa using congrFun eq (e i))
  have z := r.leg (R.map g) _ nz (f i) (g i) hd
  simp only [Layout.map_comap,Layout.map_prod,Layout.map_atom,hfg]
  filter_upwards [z] with w hw
  rw [←r.on_id _ _ w,←r.on_id (((atom (g i) A).prod (R.map g)).comap e) _ w,r.comap,r.comap,r.on_id,r.on_id]
  exact hw

lemma move_on (L : Layout J Y) (T : Y → K) (ne : T ≠ 0)
    (f g : J → Plane) (s : Finset J) (h : ∀ i ∈ L.supp, i ∉ s → f i = g i)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, |r.real (L.map f) T w - r.real (L.map g) T w| ≤
      (∑ i ∈ s, dist (f i) (g i) * log (Nat.card (L.Leg i))) + δ := by
  induction s using Finset.induction_on generalizing f δ with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp))]
    simp [hd.le]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    filter_upwards [r.moved L T ne f k i ko (half_pos hd),ih k h' (half_pos hd)] with u e e'
    rw [Finset.sum_insert hi]
    rw [ki] at e
    have eq : (∑ i ∈ s, dist (k i) (g i) * log (Nat.card (L.Leg i))) =
        ∑ i ∈ s, dist (f i) (g i) * log (Nat.card (L.Leg i)) :=
      Finset.sum_congr rfl fun j hj => by rw [← ko _ (ne_of_mem_of_not_mem hj hi)]
    rw [eq] at e'
    refine (abs_sub_le _ (r.real (L.map k) T u) _).trans ?_
    linarith only [e,e']

lemma move_le (L : Layout J Y) (T : Y → K) (ne : T ≠ 0)
    (f g : J → Plane) {d : ℝ} (hd : ∀ i ∈ L.supp, dist (f i) (g i) ≤ d)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ w in G, |r.real (L.map f) T w - r.real (L.map g) T w| ≤ d * log (Nat.card Y) + δ := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  have h := r.move_on L T ne f g L.finite_supp.toFinset
    (fun i hi hn => (hn (L.finite_supp.mem_toFinset.mpr hi)).elim) pos
  filter_upwards [h] with _ e
  refine e.trans (add_le_add_left ?_ _)
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_natCast_nonneg _)

end Family
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
