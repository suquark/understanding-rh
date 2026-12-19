module
public import RH.Prices.Station.FinitePrice
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Each branch is a conjunction. A finite choice of branches may vary with
the requested accuracy. Even so, one branch works exactly. -/
@[expose] public noncomputable section
namespace FinitePrice
open scoped Classical
variable {X : Type*}

def Fits (s : Finset (Row X)) (ε : ℝ) (x : Point X) : Prop := ∀ r ∈ s, r.value x ≤ ε

def FiniteTest (P : ℝ → Point X → Prop) : Prop :=
  ∃ S : Finset (Finset (Row X)), ∀ ε x, P ε x ↔ ∃ s ∈ S, Fits s ε x

def Affine (f : Point X → ℝ) : Prop :=
  ∃ a : X → ℝ, ∀ i x t, f (Function.update x i t) = f x + a i * (t - x i)

namespace Affine
variable {f g : Point X → ℝ}

theorem const (c : ℝ) : Affine (fun _ : Point X => c) :=
  ⟨fun _ => 0,by simp⟩

theorem coord (k : X) : Affine (fun x : Point X => x k) := by
  refine ⟨fun i => if k = i then 1 else 0,?_⟩
  intro i x t
  by_cases h : k = i
  · subst k; simp
  simp [h]

theorem add (hf : Affine f) (hg : Affine g) : Affine (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i + b i,fun i x t => by dsimp only; rw [ha,hb]; ring⟩

theorem sub (hf : Affine f) (hg : Affine g) : Affine (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i - b i,fun i x t => by dsimp only; rw [ha,hb]; ring⟩

theorem neg (hf : Affine f) : Affine (fun x => -f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => -a i,fun i x t => by dsimp only; rw [ha]; ring⟩

theorem scale (c : ℝ) (hf : Affine f) : Affine (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => c * a i,fun i x t => by dsimp only; rw [ha]; ring⟩

theorem test (hf : Affine f) : FiniteTest (fun ε x => f x ≤ ε) := by
  obtain ⟨a,ha⟩ := hf
  let r : Row X := ⟨f,a,1,ha⟩
  exact ⟨{{r}},by simp [Fits,r]⟩

end Affine

namespace FiniteTest
variable {P Q : ℝ → Point X → Prop}

theorem congr (p : FiniteTest P) (h : ∀ ε x, P ε x ↔ Q ε x) : FiniteTest Q := by
  obtain ⟨s,hs⟩ := p
  exact ⟨s,fun e x => (h e x).symm.trans (hs e x)⟩

theorem both (p : FiniteTest P) (q : FiniteTest Q) :
    FiniteTest (fun ε x => P ε x ∧ Q ε x) := by
  obtain ⟨s,hs⟩ := p
  obtain ⟨t,ht⟩ := q
  refine ⟨(s ×ˢ t).image (fun z => z.1 ∪ z.2),?_⟩
  intro e x
  dsimp only
  rw [hs,ht]
  constructor
  · rintro ⟨⟨a,ha,u⟩,⟨b,hb,v⟩⟩
    refine ⟨_,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,fun r hr => ?_⟩
    exact (Finset.mem_union.mp hr).elim (u r) (v r)
  · rintro ⟨_,hab,ok⟩
    obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact ⟨⟨a,ha,fun i hi => ok _ (Finset.mem_union_left _ hi)⟩,
      ⟨b,hb,fun i hi => ok _ (Finset.mem_union_right _ hi)⟩⟩

theorem either (p : FiniteTest P) (q : FiniteTest Q) :
    FiniteTest (fun ε x => P ε x ∨ Q ε x) := by
  obtain ⟨s,hs⟩ := p
  obtain ⟨t,ht⟩ := q
  refine ⟨s ∪ t,fun e x => ?_⟩
  dsimp only
  rw [hs,ht]
  constructor
  · rintro (⟨a,h,u⟩|⟨a,h,u⟩)
    · exact ⟨a,Finset.mem_union_left _ h,u⟩
    · exact ⟨a,Finset.mem_union_right _ h,u⟩
  · rintro ⟨a,h,u⟩
    exact (Finset.mem_union.mp h).elim (fun h => .inl ⟨a,h,u⟩) (fun h => .inr ⟨a,h,u⟩)

theorem all {I : Type*} [Fintype I] {F : I → ℝ → Point X → Prop}
    (h : ∀ i, FiniteTest (F i)) : FiniteTest (fun ε x => ∀ i, F i ε x) := by
  suffices ∀ s : Finset I, FiniteTest (fun ε x => ∀ i ∈ s, F i ε x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨{∅},by simp [Fits]⟩
  | @insert a s _ ih =>
    exact ((h a).both ih).congr (fun e x => by simp)

theorem exact_table [Fintype X] (p : FiniteTest P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x, P ε x) : ∃ x, P 0 x := by
  obtain ⟨S,eq⟩ := p
  have fixed : ∃ s ∈ S, ∀ ε : ℝ, 0 < ε → ∃ x, Fits s ε x := by
    by_contra! bad
    have fail (T : Finset (Finset (Row X))) (sub : T ⊆ S) :
        ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ T, ∀ x, ¬ Fits s ε x := by
      induction T using Finset.induction_on with
      | empty => exact ⟨1,one_pos,by simp⟩
      | @insert a t _ ih =>
        obtain ⟨u,hu,none⟩ := bad a (sub (Finset.mem_insert_self ..))
        obtain ⟨v,hv,rest⟩ := ih (fun i hi => sub (Finset.mem_insert_of_mem hi))
        refine ⟨min u v,lt_min hu hv,?_⟩
        intro b hb x good
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact none x (fun r hr => (good r hr).trans (min_le_left ..))
        exact rest b hb x (fun r hr => (good r hr).trans (min_le_right ..))
    obtain ⟨ε,pos,none⟩ := fail S (Finset.Subset.refl S)
    obtain ⟨x,hx⟩ := h ε pos
    obtain ⟨s,hs,yes⟩ := (eq _ _).mp hx
    exact none s hs x yes
  obtain ⟨s,hs,good⟩ := fixed
  let b (r : Row X) := {r with noise := 1}
  have iff (e x) : holds (s.image b) e x ↔ Fits s e x := by simp [holds,b,Fits]
  have use : uses (s.image b) Finset.univ := by
    intro r _ x y hxy
    rw [show x = y from funext fun i => hxy i (Finset.mem_univ i)]
  obtain ⟨x,hx⟩ := exact_on use (fun e he => by
    obtain ⟨x,hx⟩ := good e he
    exact ⟨x,(iff _ _).mpr hx⟩)
  exact ⟨x,(eq 0 x).mpr ⟨s,hs,(iff _ _).mp hx⟩⟩

end FiniteTest

theorem Affine.abs_test {f : Point X → ℝ} (hf : Affine f) :
    FiniteTest (fun ε x => |f x| ≤ ε) :=
  (hf.test.both hf.neg.test).congr (fun e x => by
    simp only [abs_le,neg_le]; tauto)

end FinitePrice
