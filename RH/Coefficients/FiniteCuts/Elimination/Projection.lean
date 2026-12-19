module
public import RH.Geometry.Approximation.Match
public import Mathlib.Tactic.Linarith

/-! Finite unions of systems of weak linear inequalities.
Eliminate arbitrary real variables using the project's finite back substitution. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace Classical

abbrev Row (E : Type) [AddCommGroup E] [Module ℝ E] := (E →ₗ[ℝ] ℝ) × ℝ
abbrev Systems (E : Type) [AddCommGroup E] [Module ℝ E] := Finset (Finset (Row E))

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def value (x : E) : Row E →ₗ[ℝ] ℝ where
  toFun r := r.1 x + r.2
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

def slope (u : E) : Row E →ₗ[ℝ] ℝ where
  toFun r := r.1 u
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def valid (f : Systems E) (x : E) : Prop :=
  ∃ b ∈ f, ∀ r ∈ b, value x r ≤ 0

def Poly (P : E → Prop) : Prop :=
  ∃ f : Systems E, ∀ x, P x ↔ valid f x

namespace Poly

variable {P Q : E → Prop}

theorem change (h : Poly P) (e : ∀ x, P x ↔ Q x) : Poly Q := by
  obtain ⟨f,h⟩ := h
  exact ⟨f, fun x => (e x).symm.trans (h x)⟩

theorem either (hp : Poly P) (hq : Poly Q) : Poly (fun x => P x ∨ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨f ∪ g, fun x => ?_⟩
  simp only [hf,hg]
  constructor
  · rintro (⟨b,h,v⟩ | ⟨b,h,v⟩)
    · exact ⟨b,Finset.mem_union_left _ h,v⟩
    · exact ⟨b,Finset.mem_union_right _ h,v⟩
  · rintro ⟨b,h,v⟩
    exact (Finset.mem_union.mp h).imp (fun h => ⟨b,h,v⟩) (fun h => ⟨b,h,v⟩)

theorem both (hp : Poly P) (hq : Poly Q) : Poly (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨Finset.image₂ (· ∪ ·) f g, fun x => ?_⟩
  simp only [hf,hg]
  constructor
  · rintro ⟨⟨a,ha,h⟩,⟨b,hb,k⟩⟩
    exact ⟨_, Finset.mem_image₂.mpr ⟨a,ha,b,hb,rfl⟩,
       fun r hr => (Finset.mem_union.mp hr).elim (h r) (k r)⟩
  · rintro ⟨d,hd,v⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hd
    exact ⟨⟨a,ha,fun r h => v r (Finset.mem_union_left _ h)⟩,
           ⟨b,hb,fun r h => v r (Finset.mem_union_right _ h)⟩⟩

theorem atom (r : Row E) : Poly (fun x => value x r ≤ 0) :=
  ⟨{{r}}, by intro x; simp only [valid, Finset.mem_singleton, exists_eq_left, forall_eq]⟩

theorem pull (hp : Poly P) (w : F →ₗ[ℝ] E) : Poly (fun x => P (w x)) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f.image (fun b => b.image (fun r => (r.1.comp w, r.2))), fun x => ?_⟩
  simp only [hf]
  simp only [valid, Finset.exists_mem_image, Finset.forall_mem_image]
  rfl

private theorem translate (r : Row E) (x u : E) (t : ℝ) :
    value (x+t • u) r = value x r + slope u r * t := by
  simp [value,slope]
  ring

theorem along (hp : Poly P) (u : E) : Poly (fun x => ∃ t : ℝ, P (x+t • u)) := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f.image (fun b => Motzkin.cut b (slope u)), fun x => ?_⟩
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨b,hb,all⟩ := (hf _).mp ht
    refine ⟨_, Finset.mem_image_of_mem _ hb, fun r hr => ?_⟩
    have cv : Convex ℝ {r : Row E | value (x+t • u) r ≤ 0} :=
      convex_halfSpace_le (value (x+t • u)).isLinear 0
    obtain ⟨v,flat⟩ := Motzkin.cut_keep cv all (slope u) r hr
    change value (x+t • u) r ≤ 0 at v
    rwa [translate,flat,zero_mul,add_zero] at v
  · rintro ⟨c,hc,h⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨Motzkin.solve b (slope u) (value x) 0, (hf _).mpr ⟨b,hb,?_⟩⟩
    intro r hr
    rw [translate]
    exact Motzkin.solve_spec b (slope u) (value x) 0 h r hr

theorem dropReal {S : E × ℝ → Prop} (hs : Poly S) :
    Poly (fun x => ∃ t : ℝ, S (x,t)) := by
  have q := (hs.along (0,1)).pull (LinearMap.inl ℝ E ℝ)
  simpa using q

theorem dropPlane {S : E × Plane → Prop} (hs : Poly S) :
    Poly (fun x => ∃ y : Plane, S (x,y)) := by
  let w : ((E × ℝ) × ℝ) →ₗ[ℝ] (E × Plane) := {
    toFun := fun v => (v.1.1, !₂[v.1.2,v.2])
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i <;> simp
    map_smul' := by
      intro a x
      apply Prod.ext
      · rfl
      · ext i
        fin_cases i <;> simp }
  apply ((hs.pull w).dropReal.dropReal).change
  intro x
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨!₂[u,v],h⟩
  · rintro ⟨y,h⟩
    have id : !₂[y 0,y 1] = y := by ext i; fin_cases i <;> simp
    exact ⟨y 0,y 1,show S (x,!₂[y 0,y 1]) from by rwa [id]⟩


/-- One violated row in each branch gives an interval of exclusion. -/
theorem exclude {P : ℝ → Prop} (hp : Poly P) (h0 : ¬ P 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ e : ℝ, 0 ≤ e → e < d → ¬ P e := by
  obtain ⟨f,h⟩ := hp
  simp only [h] at h0 ⊢
  clear h
  induction f using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun e _ _ h => by simp [valid] at h⟩
  | @insert b f _ ih =>
    simp only [valid, Finset.exists_mem_insert, not_or] at h0
    obtain ⟨d, hd, hx⟩ := ih h0.2
    have hb := h0.1
    push Not at hb
    obtain ⟨r,hr,bad⟩ := hb
    have hrow : ∃ d' : ℝ, 0 < d' ∧ ∀ e : ℝ, 0 ≤ e → e < d' → 0 < value e r := by
      by_cases neg : slope 1 r < 0
      · refine ⟨value 0 r / -(slope 1 r), div_pos bad (neg_pos.mpr neg), ?_⟩
        intro e _ he
        have := (lt_div_iff₀ (neg_pos.mpr neg)).mp he
        have q := translate r 0 1 e
        simp only [smul_eq_mul, mul_one, zero_add] at q
        rw [q]
        linarith
      · refine ⟨1,one_pos,?_⟩
        intro e he _
        have q := translate r 0 1 e
        simp only [smul_eq_mul, mul_one, zero_add] at q
        rw [q]
        exact add_pos_of_pos_of_nonneg bad (mul_nonneg (le_of_not_gt neg) he)
    obtain ⟨d',hd',step⟩ := hrow
    refine ⟨min d d', lt_min hd hd', fun e he hh => ?_⟩
    rw [lt_min_iff] at hh
    simp only [valid, Finset.exists_mem_insert, not_or]
    exact ⟨fun ok => (step e he hh.2).not_ge (ok r hr), hx e he hh.1⟩

end Poly
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
