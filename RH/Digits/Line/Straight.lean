module
public import RH.Digits.Line.Local
public import RH.Digits.Labels.Cell
import all RH.Bounds.Cold.PairedTables
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace UniformDigits.Straight
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Finset Cell Line
open scoped Classical RealInnerProductSpace

variable {Ω : Type*} {μ : Filter Ω} {G I E : Type} [AddCommGroup G] [Finite G]
  {q : ℕ} [Fact q.Prime] {J : Ice μ (ZMod q)} {V : View Plane I}
  {A B U W N R : Cell} {d e x y : Plane} {x₁ x₂ y₁ y₂ : I → G}

lemma edgePoint {K : Cell} (hne : x ≠ y) (hx : x ∈ K ⊔ seg y) :
    ∃ t : ℝ, 0 ≤ t ∧ point x (x-y) t ∈ K := by
  have mem : x ∈ convexHull ℝ (insert y (K : Set Plane)) := by
    change x ∈ ((K ⊔ seg y : Cell) : Set Plane) at hx
    rw [coe_sup] at hx
    refine convexHull_min ?_ (convex_convexHull ℝ _) hx
    apply Set.union_subset
    · exact Set.Subset.trans (Set.subset_insert _ _) (subset_convexHull _ _)
    · change convexHull ℝ (insert 0 (↑({y} : Finset Plane) : Set Plane)) ⊆ _
      apply convexHull_mono
      simp [Set.insert_subset_iff]
  rw [convexHull_insert ⟨0,K.zero_mem⟩, K.convex.convexHull_eq] at mem
  obtain ⟨u,hu,z,hz,a,b,ha,hb,s,rel⟩ := mem_convexJoin.mp mem
  have h : u = y := hu
  subst u
  have bp : 0 < b := lt_of_le_of_ne hb (fun h => by
    have : a = 1 := by linarith only [s,h]
    apply hne
    simpa [this,←h] using rel.symm)
  refine ⟨a/b,div_nonneg ha bp.le,?_⟩
  have eq : point x (x-y) (a/b) = z := by
    have e : b • (point x (x-y) (a/b)) = b • z := by
      rw [point,smul_add,smul_smul,mul_div_cancel₀ _ bp.ne',smul_sub,←add_sub_assoc,
        ←add_smul,add_comm b a,s,one_smul,←rel,add_sub_cancel_left]
    exact (smul_right_injective _ bp.ne') e
  rwa [eq]

lemma pair_at [Finite I] [Nonempty I]
    (a b u v : I → G) (eq : a+b = u+v)
    (ha : onRay V.center d e a) (hb : onRay V.center d e b)
    (hu : onRay V.center d (-e) u) (hv : onRay V.center d (-e) v) :
    Known J V d (a+b) := by
  let f : Fin 2 → I → G := ![a,b]
  let g : Fin 2 → I → G := ![u,v]
  have s : ∑ i, f i = a+b := by rw [Fin.sum_univ_two];rfl
  have t : ∑ i, g i = u+v := by rw [Fin.sum_univ_two];rfl
  rw [←s]
  intro W hw n hn
  have lift {x : I → G} {l : Plane} (h : onRay V.center d l x) : onRay W.center d l x := by
    obtain ⟨k,hk,at_k⟩ := h
    exact ⟨k,hk,at_k.mono (View.center_mono hw)⟩
  refine meet J (e:=e) ?_ ?_ (s.trans (eq.trans t.symm)) (by positivity)
  · intro i _
    fin_cases i
    · exact lift ha
    · exact lift hb
  · intro i _
    fin_cases i
    · exact lift hu
    · exact lift hv

section
variable [Finite I] [Nonempty I]

omit [AddCommGroup G] [Finite G] [Finite I] [Nonempty I] in
private lemma start (d e : Plane) {a : I → G} (h : V.center.Holds d a) :
    onRay V.center d e a :=
  ⟨0,le_rfl,by simpa [Line.point] using h⟩

/-- At x, the records of the other expression lie on the far side of
the other endpoint y. The direction is fixed before any prices are chosen. -/
theorem at_left
    (hne : x ≠ y) (hx : x ∈ U ⊔ seg y) (hy : y ∈ W ⊔ seg x)
    (ha : V.center.HoldsOn U x₁) (hb : V.center.Holds x x₂)
    (hc : V.center.HoldsOn W y₁) (hd : V.center.Holds y y₂)
    (eq : x₁+x₂ = y₁+y₂) : Known J V x (x₁+x₂) := by
  obtain ⟨l,hl,L⟩ := edgePoint hne hx
  obtain ⟨r,hr,R⟩ := edgePoint hne.symm hy
  refine pair_at _ _ _ _ eq (e:=x-y) ⟨l,hl,ha _ L⟩ (start _ _ hb) ?_ ?_
  · refine ⟨1+r,by linarith,?_⟩
    rw [show point x (-(x-y)) (1+r) = point y (y-x) r by unfold point; module]
    exact hc _ R
  · exact ⟨1,zero_le_one,by simpa [point] using hd⟩

/-- A known total at an intermediate site splits for free. This also
covers the coincident endpoints in the four-record rule. -/
theorem at_middle (hx : x ∈ U ⊔ W)
    (ha : V.center.HoldsOn U x₁) (hb : V.center.Holds x x₂)
    (hc : V.center.HoldsOn W y₁) (hd : V.center.Holds x y₂)
    (eq : x₁+x₂ = y₁+y₂) : Known J V x (x₁+x₂) := by
  change x ∈ ((U ⊔ W : Cell) : Set Plane) at hx
  rw [coe_sup,U.convex.convexHull_union W.convex ⟨_,U.zero_mem⟩ ⟨_,W.zero_mem⟩] at hx
  obtain ⟨a,ha',b,hb',l,r,hl,hr,sum,rel⟩ := mem_convexJoin.mp hx
  refine pair_at _ _ _ _ eq (e:=a-b) ?_ (start _ _ hb) ?_ (start _ _ hd)
  · refine ⟨r,hr,?_⟩
    have e : point x (a-b) r = a := by
      rw [point,← rel,smul_sub]
      calc
        _ = (l+r) • a := by module
        _ = a := by rw [sum,one_smul]
    rw [e]
    exact ha _ ha'
  · refine ⟨l,hl,?_⟩
    have e : point x (-(a-b)) l = b := by
      rw [point,← rel]
      calc
        _ = (l+r) • b := by module
        _ = b := by rw [sum,one_smul]
    rw [e]
    exact hc _ hb'

omit [AddCommGroup G] [Finite G] in
lemma extend_site {s : Plane} {z : I → G} (h : Known J V s z) :
    Free J V (View.copies (seg s).vertices z) := by
  refine h.step (copied ?_) le_sup_right
  have ok : (V ⊔ View.copy s z).center.Holds s z :=
    (Line.label z).mono (le_sup_right.trans (View.le_center _))
  have hh : (V ⊔ View.copy s z).center.HoldsOn (seg s) z :=
    View.holdsOn_hull_iff.mpr (by simpa [View.HoldsOn] using ok)
  exact hh.subset (Cell.vertices_subset _)

theorem segment_sum
    (ha : V.center.HoldsOn U x₁) (hb : V.center.Holds x x₂)
    (hc : V.center.HoldsOn W y₁) (hd : V.center.Holds y y₂)
    (eq : x₁+x₂ = y₁+y₂)
    (reach : ∀ P, max ((seg x).support P) ((seg y).support P) ≤
      max (min (U.support P) ((seg x).support P))
          (min (W.support P) ((seg y).support P))) :
    Free J V (View.copies (seg x ⊔ seg y : Cell).vertices (x₁+x₂)) := by
  have hull {u : Plane} {A B : Cell}
      (h : ∀ P, (seg u).support P ≤ max (A.support P) (B.support P)) : u ∈ A ⊔ B := by
    apply seg_le.mp
    apply (support_le_support ..).mp
    rw [support_sup]
    exact h
  by_cases ne : x=y
  · subst y
    rw [sup_idem]
    apply extend_site
    exact at_middle (hull (fun P => (le_max_left ..).trans
      ((reach P).trans (max_le_max (min_le_left ..) (min_le_left ..))))) ha hb hc hd eq
  have a : x ∈ U ⊔ seg y := hull (fun P => (le_max_left ..).trans
    ((reach P).trans (max_le_max (min_le_left ..) (min_le_right ..))))
  have b : y ∈ W ⊔ seg x := hull (fun P => (le_max_right ..).trans
    ((reach P).trans (by rw [max_comm (W.support P)]; exact max_le_max (min_le_right ..) (min_le_left ..))))
  have h : Known J V x (x₁+x₂) := at_left ne a b ha hb hc hd eq
  have i : Known J V y (y₁+y₂) := at_left (Ne.symm ne) b a hc hd ha hb eq.symm
  rw [←eq] at i
  refine ((extend_site h).sup (extend_site i)).step (copied ?_) le_sup_right
  apply View.HoldsOn.subset _ (Cell.vertices_subset _)
  exact View.holdsOn_sup_iff.mpr ⟨held (le_sup_left.trans le_sup_right),
      held (le_sup_right.trans le_sup_right)⟩
end

section
variable [Finite I] [Nonempty I]

theorem left_term {s : Plane}
    (h : s ∈ U ⊔ W) (ha : V.center.HoldsOn U x₁) (hb : V.center.HoldsOn W x₂)
    (z : V.center.Holds s (x₁+x₂)) :
    Known J V s x₁ := by
  have neg : V.center.HoldsOn W (-x₂) := fun a e => (hb a e).map Neg.neg
  have hz : V.center.Holds s (0 : I → G) := View.holds_const _ _ _
  have t : Known J V s (x₁ + 0) := at_middle h ha hz neg z (by abel)
  rwa [add_zero] at t

end

variable {ι : Type} [LinearOrder ι] [Finite I] [Nonempty I]

theorem along_order (K R : ι → Cell) (z : ι → I → G)
    (sites : ∀ i, V.center.HoldsOn (K i) (z i))
    (pass : ∀ i j, i < j → R i ≤ K j)
    (hull : ∀ i j, i < j → d ∈ K i ⊔ R i)
    (s : Finset ι) (sum : Known J V d (∑ i ∈ s, z i)) :
    ∀ i ∈ s, Known J V d (z i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro k hk
    obtain ⟨i,hi,small⟩ := s.exists_min_image id ⟨k,hk⟩
    let t := s.erase i
    have sub : t ⊂ s := erase_ssubset hi
    have lt (j : ι) (hj : j ∈ t) : i < j :=
      lt_of_le_of_ne (small j (mem_of_mem_erase hj)) (Ne.symm (ne_of_mem_erase hj))
    rw [← Finset.add_sum_erase _ z hi] at sum
    change Known J V d (z i + ∑ j ∈ t, z j) at sum
    obtain h|⟨j,hj⟩ := t.eq_empty_or_nonempty
    · have : k = i := by
        by_contra hne
        have mem : k ∈ t := mem_erase.mpr ⟨hne,hk⟩
        simp [h] at mem
      simpa [this,h] using sum
    have tail : V.center.HoldsOn (R i) (∑ j ∈ t, z j) := by
      suffices summable : ∀ u : Finset ι, u ⊆ t → V.center.HoldsOn (R i) (∑ j ∈ u, z j) from
        summable t (Subset.refl t)
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro _ w _
        rw [sum_empty]
        exact View.holds_const _ _ _
      | @insert l u ne ind =>
        intro h w hw
        rw [sum_insert ne]
        exact (sites l w (pass i l (lt l (h (mem_insert_self ..))) hw)).map₂
          (ind (fun _ h' => h (mem_insert_of_mem h')) w hw) (·+·)
    have first : Known J V d (z i) := by
      refine sum.step (left_term (hull _ _ (lt j hj))
        ((sites i).mono (View.center_mono le_sup_left))
        (tail.mono (View.center_mono le_sup_left)) ?_) le_sup_right
      exact (Line.label _).mono (le_sup_right.trans (View.le_center _))
    by_cases e : k = i
    · exact e ▸ first
    have rest : Known J V d (∑ j ∈ t, z j) := by
      have a : Known J V d (z i + ∑ j ∈ t, z j - z i) := sum.apply first (·-·)
      simpa using a
    exact ih t sub rest k (mem_erase.mpr ⟨e,hk⟩)

end UniformDigits.Straight
