module
public import RH.Tensor.Layout.Geometry
public import RH.Prices.Height.Family

/-! An affine function is determined by any nonempty open interval.
Local affine representations therefore agree on the real line. -/
@[expose] public section
open Filter Topology
namespace RationalWidth

def Straight (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ᶠ x in 𝓝 t, f x = a*x + b

lemma Straight.sub {f g : ℝ → ℝ} {t : ℝ} (hf : Straight f t) (hg : Straight g t) :
    Straight (fun x => f x - g x) t := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  refine ⟨a-c,b-d,?_⟩
  filter_upwards [h,k] with x e l
  rw [e,l]; ring

lemma Straight.sum {I : Type} (s : Finset I) (f : I → ℝ → ℝ) {t : ℝ}
    (h : ∀ i ∈ s, Straight (f i) t) : Straight (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,.of_forall fun x => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,b,g⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨c,d,k⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨a+c,b+d,?_⟩
    filter_upwards [g,k] with x e l
    rw [Finset.sum_insert hi,e,l]; ring

lemma straight_abs (a r t : ℝ) (hne : r ≠ t) : Straight (fun x => a*|x-r|) t := by
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨a,-a*r,?_⟩
    filter_upwards [lt_mem_nhds h] with x hx
    rw [abs_of_pos (sub_pos.mpr hx)]; ring
  refine ⟨-a,a*r,?_⟩
  filter_upwards [gt_mem_nhds h] with x hx
  rw [abs_of_neg (sub_neg.mpr hx)]; ring

lemma straight_unique {t a b c d : ℝ}
    (h : ∀ᶠ x in 𝓝 t, a*x+b = c*x+d) : (a,b) = (c,d) := by
  obtain ⟨r,hr,ball⟩ := Metric.eventually_nhds_iff.mp h
  let x := t + r/2
  have hx : t < x := by dsimp [x]; linarith
  have e₁ := h.self_of_nhds
  have e₂ := ball (y:=x) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx)]; dsimp [x]; linarith)
  have e : (a-c)*(x-t) = 0 := by linarith only [e₁,e₂]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hx.ne'))
  subst c
  exact Prod.ext rfl (by change b = d; linarith only [e₁])

lemma straight_all (f : ℝ → ℝ) (h : ∀ t, Straight f t) :
    ∃ a : ℝ, ∀ t, f t = a*t+f 0 := by
  unfold Straight at h
  choose a b eq using h
  have localPair : IsLocallyConstant (fun x => (a x,b x)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [eventually_eventually_nhds.mpr (eq t)] with r hr
    apply straight_unique (t:=r)
    filter_upwards [eq r,hr] with x h₁ h₂
    exact h₁.symm.trans h₂
  refine ⟨a 0,fun t => ?_⟩
  have pair := Prod.mk.inj (localPair.apply_eq_of_preconnectedSpace t 0)
  rw [(eq t).self_of_nhds,pair.1,pair.2,(eq 0).self_of_nhds,mul_zero,zero_add]

end RationalWidth
