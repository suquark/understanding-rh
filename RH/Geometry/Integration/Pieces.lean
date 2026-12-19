module
public import RH.Geometry.Integration.Turn
@[expose] public noncomputable section
open Real Set Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
namespace ArcCost

def amount (f : Plane → ℝ) := sInf {v : ℝ | circle (fun x => f (point 1 x)) v}

def Has (f : Plane → ℝ) (m : ℝ) := circle (fun x => f (point 1 x)) m
def Admits (f : Plane → ℝ) := ∃ m, Has f m

lemma Has.unique {f : Plane → ℝ} {v w : ℝ} (u : Has f v) (h : Has f w) : v = w :=
  le_antisymm (circle.compare u h (fun _ _ => le_rfl)) (circle.compare h u (fun _ _ => le_rfl))

lemma Has.value {f : Plane → ℝ} {m : ℝ} (h : Has f m) : amount f = m := by
  unfold amount
  have e : {v : ℝ | circle (fun x => f (point 1 x)) v} = {m} := by
    ext v; exact ⟨fun q => h.unique q |>.symm, fun e => (show v = m from e).symm ▸ h⟩
  rw [e,csInf_singleton]

lemma Admits.has {f : Plane → ℝ} (h : Admits f) : Has f (amount f) := by
  obtain ⟨m,i⟩ := h
  rw [i.value]; exact i

lemma Total.join {f : ℝ → ℝ} {a b c v w : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (p : Total a b f v) (q : Total b c f w) : Total a c f (v+w) := by
  obtain ⟨P,F,j,d,rfl⟩ := p
  obtain ⟨Q,G,l,e,rfl⟩ := q
  let R (x : ℝ) := if x ≤ b then P x else Q x - Q b + P b
  refine ⟨R,insert b (F∪G),?_,?_,?_⟩
  · rw [← Icc_union_Icc_eq_Icc ha hb]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact j.congr (fun _ hx => ite_eq_left hx.2)
    · apply (show ContinuousOn (fun x => Q x-Q b + P b) (Icc b c) from (l.sub continuousOn_const).add continuousOn_const).congr
      intro x hx
      unfold R
      split
      next a => simp only [a.antisymm hx.1,sub_self,zero_add]
      next => rfl
  · intro x i n
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at n
    rcases lt_or_gt_of_ne n.1 with t|t
    · apply (d x ⟨i.1,t⟩ n.2.1).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds t] with y hy
      exact ite_eq_left (le_of_lt hy)
    · apply (((e x ⟨t,i.2⟩ n.2.2).sub_const (Q b)).add_const (P b)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds t] with y hy
      exact ite_eq_right hy.not_ge
  · unfold R; rw [ite_eq_left ha]
    split
    next e => rw [e.antisymm hb];ring
    next => ring

def Joins (D : ℝ → ℝ → Prop) := ∀ a b c, a ≤ b → b ≤ c → D a b → D b c → D a c

/-- Each branch uses one affine form up to its next crossing. -/
def Pieces (f : Plane → ℝ) :=
  ∀ D, Joins D → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2*π →
    (∀ c d, a ≤ c → c ≤ d → d ≤ b → ∀ p : Pair,
      (∀ x ∈ Ioo c d, f (point 1 x) = p (point 1 x)) → D c d) → D a b

lemma Pieces.admits {f : Plane → ℝ} (h : Pieces f) : Admits f := by
  let F x := f (point 1 x)
  let D (a b : ℝ) := ∃ v, Total a b F v
  have join : Joins D := by
    rintro a b c ha hb ⟨_,j⟩ ⟨_,l⟩
    exact ⟨_,j.join ha hb l⟩
  suffices i : D 0 (2*π) by
    obtain ⟨v,g⟩ := i
    refine ⟨v/2,?_⟩
    unfold Has circle;rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact g
  apply h D join _ _ le_rfl (by positivity) le_rfl
  intro a b _ _ _ p eq
  let P (x : ℝ) := (p.site 0 * sin x - p.site 1 * cos x) + p.b*x
  refine ⟨_,P,∅,by unfold P;fun_prop,?_,rfl⟩
  intro x i _
  unfold F
  rw [eq x i,Pair.apply_def,PiLp.inner_apply,Fin.sum_univ_two]
  convert! ((((hasDerivAt_sin x).const_mul (p.site 0)).sub
      ((hasDerivAt_cos x).const_mul (p.site 1))).add ((hasDerivAt_id' x).const_mul p.b))
      using 1
  simp [point]
  ring

lemma cuts {D : ℝ → ℝ → Prop} (join : Joins D) (E : Finset ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (h : ∀ c d, a ≤ c → c ≤ d → d ≤ b → (∀ x ∈ Ioo c d, x ∉ E) → D c d) : D a b := by
  induction E using Finset.induction_on generalizing a b with
  | empty => exact h _ _ le_rfl hab le_rfl (by simp)
  | @insert z E _ ih =>
    by_cases e : z ∈ Ioo a b
    · refine join _ _ _ e.1.le e.2.le (ih e.1.le ?_) (ih e.2.le ?_)
      · exact fun c d i j k n => h _ _ i j (k.trans e.2.le) fun x hx =>
          by simp [(hx.2.trans_le k).ne,n x hx]
      · exact fun c d i j k n => h _ _ (e.1.le.trans i) j k fun x hx =>
          by simp [(i.trans_lt hx.1).ne',n x hx]
    · refine ih hab fun c d i j k n => h _ _ i j k fun x hx => ?_
      have ne : x ≠ z := fun u => e (u ▸ Ioo_subset_Ioo i k hx)
      simp [ne,n x hx]

theorem signs (p : Pair) {D : ℝ → ℝ → Prop} (join : Joins D) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 2*π) (branch : ∀ c d, a ≤ c → c ≤ d → d ≤ b →
    ((∀ x ∈ Ioo c d, p (point 1 x) < 0) ∨ (∀ x ∈ Ioo c d, p (point 1 x) = 0) ∨
    (∀ x ∈ Ioo c d, 0 < p (point 1 x))) → D c d) : D a b := by
  by_cases z : p.site = 0
  · apply branch a b le_rfl hab le_rfl
    rcases lt_trichotomy p.b 0 with e|e|e
    · left;simp [Pair.apply_def,z,e]
    · right;left;simp [Pair.apply_def,z,e]
    · right;right;simp [Pair.apply_def,z,e]
  obtain ⟨δ,l,r,t,u⟩ := coordinates z
  let α := arccos (-p.b/‖p.site‖)
  let F x := p (point 1 x)
  have C : Continuous F := by unfold F point;fun_prop
  apply cuts join {δ-α,δ+α,δ+2*π-α,δ+2*π+α} hab
  intro c d i j k knot
  have nz (x) (hx : x ∈ Ioo c d) : F x ≠ 0 := by
    intro e
    have co : cos (x-δ) = -p.b/‖p.site‖ := by
      rw [eq_div_iff (norm_pos_iff.mpr z).ne',cos_sub]
      unfold F at e
      rw [Pair.apply_def,PiLp.inner_apply,Fin.sum_univ_two,t,u] at e
      simp [point] at e
      linarith only [e]
    have bounds (y : ℝ) (a : -π ≤ y) (b : y ≤ π) (h : cos y = -p.b/‖p.site‖) :
        y = -α ∨ y = α := by
      have b' : |y| = α := by unfold α;rw [← h,←cos_abs y,arccos_cos (abs_nonneg _) (abs_le.mpr ⟨a,b⟩)]
      rcases le_total 0 y with hy|hy
      · right; rwa [abs_of_nonneg hy] at b'
      · left; rw [abs_of_nonpos hy] at b'; linarith only [b']
    apply knot x hx
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases le_or_gt (x-δ) π with m|m
    · rcases bounds _ (by linarith [hx.1]) m co with h|h
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
    · rcases bounds (x-δ-2*π) (by linarith) (by linarith [hx.2]) (by rwa [cos_sub_two_pi]) with h|h
      · exact .inr (.inr (.inl (by linarith)))
      · exact .inr (.inr (.inr (by linarith)))
  apply branch c d i j k
  by_cases n : ∀ x ∈ Ioo c d, F x < 0
  · exact .inl n
  push Not at n
  obtain ⟨x,hx,g⟩ := n
  refine .inr (.inr fun y hy => lt_of_not_ge fun e => ?_)
  obtain ⟨w,hw,f⟩ := isPreconnected_Ioo.intermediate_value hy hx C.continuousOn (show 0 ∈ Icc (F y) (F x) from ⟨e,g⟩)
  exact nz w hw f
end ArcCost
