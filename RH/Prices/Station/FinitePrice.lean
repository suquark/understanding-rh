module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact feasibility of a fixed finite set of affine inequalities. Eliminate
one scalar at a time. No convergence of a sequence of solutions is needed.
-/
@[expose] public noncomputable section
namespace FinitePrice
open scoped Classical
variable {X : Type*}
abbrev Point (X : Type*) := X → ℝ

/-- The inequality is value(x) ≤ ε * noise. Noise changes under elimination. -/
structure Row (X : Type*) where
  value : Point X → ℝ
  slope : X → ℝ
  noise : ℝ
  change : ∀ i x t, value (Function.update x i t) = value x + slope i * (t - x i)

namespace Row
variable (r s : Row X) (i : X)

def add (r s : Row X) : Row X where
  value x := r.value x + s.value x
  slope j := r.slope j + s.slope j
  noise := r.noise + s.noise
  change j x t := by rw [r.change, s.change]; ring

def mul (a : ℝ) (r : Row X) : Row X where
  value x := a * r.value x
  slope j := a * r.slope j
  noise := a * r.noise
  change j x t := by rw [r.change]; ring

/-- r gives a lower endpoint and s gives an upper endpoint. -/
def compareAt (i : X) (r s : Row X) := (r.mul (s.slope i)).add (s.mul (-r.slope i))

theorem flat : (compareAt i r s).slope i = 0 := by
  change s.slope i * r.slope i + -r.slope i * s.slope i = 0
  ring

end Row

def holds (P : Finset (Row X)) (ε : ℝ) (x : Point X) : Prop :=
  ∀ r ∈ P, r.value x ≤ ε*r.noise

def shorten (P : Finset (Row X)) (i : X) : Finset (Row X) :=
  P.filter (fun r => r.slope i = 0) ∪
   ((P.filter (fun r => r.slope i < 0)) ×ˢ (P.filter (fun r => 0 < r.slope i))).image
      (fun rs => Row.compareAt i rs.1 rs.2)

theorem short_cases {P : Finset (Row X)} {i : X} {t : Row X} (ht : t ∈ shorten P i) :
    (t ∈ P ∧ t.slope i = 0) ∨
      ∃ r ∈ P, r.slope i < 0 ∧ ∃ s ∈ P, 0 < s.slope i ∧ Row.compareAt i r s = t := by
  rcases Finset.mem_union.mp ht with k|k
  · exact .inl (Finset.mem_filter.mp k)
  obtain ⟨⟨r,s⟩,k,eq⟩ := Finset.mem_image.mp k
  obtain ⟨a,b⟩ := Finset.mem_product.mp k
  exact .inr ⟨r,(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp a).2,
    s,(Finset.mem_filter.mp b).1,(Finset.mem_filter.mp b).2,eq⟩

theorem forward {P : Finset (Row X)} {ε : ℝ} {x : Point X} (i : X)
    (h : holds P ε x) : holds (shorten P i) ε x := by
  intro t ht
  rcases short_cases ht with k|⟨r,hr,neg,s,hs,pos,rfl⟩
  · exact h t k.1
  change s.slope i * r.value x + -r.slope i * s.value x ≤
    ε * (s.slope i * r.noise + -r.slope i * s.noise)
  apply (add_le_add (mul_le_mul_of_nonneg_left (h _ hr) pos.le)
    (mul_le_mul_of_nonneg_left (h _ hs) (neg_nonneg.mpr neg.le))).trans
  exact le_of_eq (by ring)

private theorem interval {A : Type*} (l u : Finset A) (a b : A → ℝ)
    (h : ∀ i ∈ l, ∀ j ∈ u, a i ≤ b j) :
    ∃ t : ℝ, (∀ i ∈ l, a i ≤ t) ∧ ∀ j ∈ u, t ≤ b j := by
  by_cases hl : l.Nonempty
  · obtain ⟨i,hi,big⟩ := l.exists_max_image a hl
    exact ⟨a i,big,h i hi⟩
  by_cases hu : u.Nonempty
  · obtain ⟨j,_,small⟩ := u.exists_min_image b hu
    exact ⟨b j,fun i hi => (hl ⟨i,hi⟩).elim,small⟩
  exact ⟨0,fun i hi => (hl ⟨i,hi⟩).elim,fun j hj => (hu ⟨j,hj⟩).elim⟩

theorem back {P : Finset (Row X)} {i : X} {x : Point X}
    (h : holds (shorten P i) 0 x) : ∃ y, holds P 0 y := by
  let l := P.filter (fun r => r.slope i < 0)
  let u := P.filter (fun r => 0 < r.slope i)
  obtain ⟨t,lo,hi⟩ := interval l u (fun r => r.value x / (-r.slope i))
    (fun s => -s.value x / s.slope i) (by
      intro r hr s hs
      have neg := (Finset.mem_filter.mp hr).2
      have pos := (Finset.mem_filter.mp hs).2
      have e := h _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(r,s),Finset.mem_product.mpr ⟨hr,hs⟩,rfl⟩))
      rw [zero_mul] at e
      change s.slope i * r.value x + -r.slope i * s.value x ≤ 0 at e
      rw [div_le_div_iff₀ (neg_pos.mpr neg) pos]
      linarith only [e])
  refine ⟨Function.update x i (x i + t),?_⟩
  intro r hr
  rw [r.change,add_sub_cancel_left,zero_mul]
  rcases lt_trichotomy (r.slope i) 0 with neg|eq|pos
  · have w := (div_le_iff₀ (neg_pos.mpr neg)).mp (lo r (Finset.mem_filter.mpr ⟨hr,neg⟩))
    linarith only [w]
  · have w := h r (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,eq⟩))
    simpa only [eq,zero_mul,add_zero] using w
  · have w := (le_div_iff₀ pos).mp (hi r (Finset.mem_filter.mpr ⟨hr,pos⟩))
    linarith only [w]

def uses (P : Finset (Row X)) (s : Finset X) : Prop :=
  ∀ r ∈ P, ∀ x y : Point X, (∀ i ∈ s, x i = y i) → r.value x = r.value y

theorem fewer {P : Finset (Row X)} {s : Finset X} {i : X}
    (h : uses P (insert i s)) : uses (shorten P i) s := by
  intro t ht x y eq
  have flat : t.slope i = 0 := by
    rcases short_cases ht with k|⟨r,_,_,v,_,_,rfl⟩
    · exact k.2
    exact Row.flat ..
  have e : ∀ j ∈ insert i s, (Function.update x i (y i)) j = y j := by
    intro j hj
    by_cases ji : j = i
    · simp [ji]
    rw [Function.update_of_ne ji,eq j ((Finset.mem_insert.mp hj).resolve_left ji)]
  have key : t.value (Function.update x i (y i)) = t.value y := by
    rcases short_cases ht with k|⟨r,hr,_,v,hv,_,rfl⟩
    · exact h _ k.1 _ _ e
    simp only [Row.compareAt, Row.add, Row.mul, h _ hr _ _ e, h _ hv _ _ e]
  rwa [t.change,flat,zero_mul,add_zero] at key

theorem exact_on {P : Finset (Row X)} {s : Finset X} (hp : uses P s)
    (all : ∀ ε : ℝ, 0 < ε → ∃ x, holds P ε x) : ∃ x, holds P 0 x := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨0,?_⟩
    intro r hr
    rw [zero_mul]
    by_contra! bad
    let e := r.value 0 / (|r.noise| + 1)
    have pos : 0 < |r.noise| + 1 := by linarith [abs_nonneg r.noise]
    have he : 0 < e := div_pos bad pos
    obtain ⟨x,hx⟩ := all e he
    have low := hx r hr
    rw [hp r hr x 0 (by simp)] at low
    have inc : e*r.noise < e*(|r.noise| + 1) :=
      mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt (lt_add_one _)) he
    rw [show e*(|r.noise|+1) = r.value 0 from div_mul_cancel₀ _ pos.ne'] at inc
    exact inc.not_ge low
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := ih (fewer hp) (fun ε he => by
      obtain ⟨x,hx⟩ := all ε he
      exact ⟨x,forward i hx⟩)
    exact back hx

end FinitePrice
