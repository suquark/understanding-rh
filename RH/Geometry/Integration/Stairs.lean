-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Integration.Abel
@[expose] public noncomputable section
open Real Set Topology Filter
open scoped Classical
namespace ArcCost

def Forever (f : ℝ → ℝ) (v : ℝ) :=
  ∃ (P : ℝ → ℝ), Tendsto P atTop (𝓝 v) ∧ ∀ b, 0 < b → Total 0 b f (P b)

namespace Forever
variable {v w : ℝ} {f g : ℝ → ℝ}

lemma zero : Forever (fun _ => 0) 0 :=
  ⟨_,tendsto_const_nhds,fun b _ => Total.zero _ b⟩

lemma add (u : Forever f v) (t : Forever g w) :
    Forever (fun x => f x + g x) (v+w) := by
  obtain ⟨P,h,d⟩ := u
  obtain ⟨Q,k,e⟩ := t
  exact ⟨_,h.add k,fun b hi => (d b hi).add (e b hi)⟩

lemma scale (u : Forever f v) (l : ℝ) : Forever (fun x => l * f x) (l*v) := by
  obtain ⟨P,h,d⟩ := u
  exact ⟨_,h.const_mul l,fun b hi => (d b hi).scale l⟩

lemma congr (u : Forever f v) (h : ∀ x, 0 < x → f x = g x) : Forever g v := by
  obtain ⟨P,e,d⟩ := u
  exact ⟨_,e,fun b hi => (d b hi).congr fun x i => h x i.1⟩

lemma compare (u : Forever f v) (t : Forever g w) (h : ∀ x, 0 < x → f x ≤ g x) :
    v ≤ w := by
  obtain ⟨P,e,d⟩ := u
  obtain ⟨Q,j,k⟩ := t
  exact le_of_tendsto_of_tendsto e j ((eventually_gt_atTop (0:ℝ)).mono fun b hb =>
    (d b hb).compare (k b hb) hb.le fun x i => h x i.1)

lemma after {a : ℝ} (ha : 0 < a) (P : ℝ → ℝ) (zero : P a = 0)
    (C : ContinuousOn P (Ici a)) (lim : Tendsto P atTop (𝓝 v))
    (before : ∀ x, 0 < x → x < a → f x = 0)
    (D : ∀ x, a < x → HasDerivAt P (f x) x) : Forever f v := by
  let q (x : ℝ) := max a x
  have l : Tendsto (P ∘ q) atTop (𝓝 v) := lim.congr' ((eventually_ge_atTop a).mono
    fun x hx => by simp [q,max_eq_right hx])
  refine ⟨_,l,fun b _ => ⟨P ∘ q,{a},C.comp (continuous_const.max continuous_id).continuousOn
    (fun _ _ => le_max_left _ _),?_,by simp [q,max_eq_left ha.le,zero]⟩⟩
  intro x i n
  rcases lt_or_gt_of_ne (show x ≠ a by simpa using n) with h | h
  · rw [before x i.1 h]
    apply (hasDerivAt_const x (P a)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [q,max_eq_left (le_of_lt hz)]
  · apply (D x h).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [q,max_eq_right (le_of_lt hz)]
end Forever

def stepPrimitive (a s : ℝ) := (arccos (a/s) / a - root s a / s^2) * (2/π)

theorem step_total {a : ℝ} (ha : 0 < a) :
    Forever (fun s => (4/π)/s^3 * root s a) (1/a) := by
  have cp (x : ℝ) (hx : x ∈ Ici a) : x ≠ 0 := (ha.trans_le hx).ne'
  apply Forever.after ha (stepPrimitive a)
  · simp [stepPrimitive,root,ha.ne']
  · unfold stepPrimitive root
    fun_prop (disch := intro x hx; first | exact ha.ne' | exact cp x hx | exact pow_ne_zero _ (cp x hx) | exact pi_ne_zero)
  · have ra : Tendsto (fun s : ℝ => a/s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have rz : Tendsto (fun s => root s a / s^2) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_const_nhds.div_atTop (a:=1) tendsto_id)
      · exact Eventually.of_forall fun s => by unfold root; positivity
      filter_upwards [eventually_gt_atTop a] with s hs
      have sp := ha.trans hs
      have b : root s a ≤ s := by nlinarith [root_sq ha.le hs.le]
      exact (div_le_div_of_nonneg_right b (sq_nonneg s)).trans_eq (by simp only [id]; field_simp)
    have v := ((((continuous_arccos.tendsto _).comp ra).div_const a).sub rz).mul_const (2/π)
    rw [arccos_zero,sub_zero,show π / 2 / a * (2/π) = 1/a by field_simp] at v
    exact v
  · intro x hx l
    rw [root,sqrt_eq_zero_of_nonpos (by nlinarith),mul_zero]
  · intro x h
    have xp := ha.trans h
    have r := root_pos ha.le h
    have e := root_sq ha.le h.le
    have d : HasDerivAt (fun t => arccos (a/t))
        (-(1/(root x a / x))*((0*x-a*1)/x^2)) x := by
      apply cos_der ((hasDerivAt_const x a).div (hasDerivAt_id' x) xp.ne') (by positivity)
      dsimp
      field_simp
      exact e
    have dr : HasDerivAt (fun t => root t a) ((2*x)/(2*root x a)) x := by
      convert! (((hasDerivAt_id' x).fun_pow 2).sub_const (a^2)).sqrt
        (by dsimp; nlinarith : x^2 - a^2 ≠ 0) using 1
      norm_num [root]
    convert! (((d.div_const a).sub (dr.div ((hasDerivAt_id' x).fun_pow 2)
      (pow_ne_zero _ xp.ne'))).mul_const (2/π)) using 1
    norm_num
    field_simp
    nlinarith only [e]
end ArcCost
