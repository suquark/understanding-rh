module
public import RH.Geometry.Sharing.Lanes.PaperJoint
import RH.Prices.Views.Restrictions
import RH.Prices.Views.Pure

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
variable {C J : Type} [Fintype C]
/-- The same source sector suffices. Only the columns in the image of g
are needed. Neither an ordering on J nor a finiteness assumption on J is used. -/
theorem contract_visible
    (a : Graded K (L × C) X I) (b : Graded K L X I)
    (hrow : a.row = b.row) (htap : a.tap = b.tap)
    (hcoeff : ∀ l c, a.coeff (l, c) = b.coeff l)
    (V : View Plane L) (s : Plane) (g : L → J)
    (ha : V.comap Prod.fst ≤ a.label)
    (hb : b.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : a.label.Has s (fun z => fun j : Set.range g => D z j))
    (hdecode : ∀ l (j : Set.range g), ∑ c, A (l,c) * D (l,c) j = if g l = j then 1 else 0)
    (n : ℕ) (d : Deg X I) :
    (seen (a.sectorView n d) (a.sector n d)).Res (seen (b.sectorView n d) (b.sector n d)) := by
  classical
  let P := (Fin n → L) × Word n d
  let Q := (Fin n → L × C) × Word n d
  let Z := Fin n → Set.range g
  let f : Q → P := fun z => (Prod.fst ∘ z.1, z.2)
  let mark : P → Z := fun y i => ⟨g (y.1 i), y.1 i, rfl⟩
  let W := (V.center.pow n).prod ((b.degreeView.pow n).comap (Word.val (n := n) (d := d)))
  let out : Layout Plane Z := .atom s Z
  let j : P → P × Z := fun y => (y,mark y)
  have ji : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have deg : a.degreeView = b.degreeView := by simp [degreeView, hrow, htap]
  have forward : W.comap f ≤ a.sectorView n d := by
    have h := (V.comap_center_le Prod.fst).trans (View.center_mono ha)
    rw [sectorView, deg]
    intro r x y hr
    exact ⟨fun i => h (hr.1 i),hr.2⟩
  have back : b.sectorView n d ≤ (W.prod out.view).comap j := by
    have h := View.center_mono hb
    rw [View.center_sup_left] at h
    intro r x y hr
    exact ⟨fun i => h ⟨hr.1.1 i,fun hs => congrArg Subtype.val (congrFun (hr.2 hs) i)⟩,hr.1.2⟩
  let O := (⊤ : Subring K)
  let a₀ (x : L × C) : O := ⟨A x,trivial⟩
  let d₀ (x : L × C) (z : Set.range g) : O := ⟨D x z,trivial⟩
  let k : Q × Z → O := fun w => ∏ i, a₀ (w.1.1 i) * d₀ (w.1.1 i) (w.2 i)
  let := Fintype.ofFinite Q
  apply Obj.res_obj.mpr
  apply Layout.ires_top.mp
  refine View.IRes.trans ?_ (View.ires_of_push O (b.sector n d) j back)
  refine View.ires_kernel_image (R := O) (k := k) forward ?_ ?_
  · apply View.pure_prod
    intro i _
    apply View.Pure.mul
    · exact View.Has.pure (s := 0) fun _ _ h => congrArg a₀ ((h.1.1 i).2 rfl)
    · apply View.Has.pure (s := s)
      intro x y h
      apply Subtype.ext
      change D (x.1.1 i) (x.2 i).val = D (y.1.1 i) (y.2 i).val
      rw [show x.2 = y.2 from h.2 rfl]
      exact congrFun (hD (h.1.1 i).1) (y.2 i)
  intro y z
  let src : (Fin n → C) → Q := fun c => (fun i => (y.1 i, c i), y.2)
  have sum : (∑ x with f x = y, a.sector n d x * (k (x,z) : K)) =
      ∑ c : Fin n → C, b.sector n d y * ∏ i, (A (y.1 i,c i) * D (y.1 i,c i) (z i)) := by
    symm
    apply Finset.sum_bij (fun c _ => src c)
    · exact fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact fun c _ c' _ h => funext fun i =>
        congrArg Prod.snd (congrFun (congrArg Prod.fst h) i)
    · intro x hx
      obtain rfl : f x = y := (Finset.mem_filter.mp hx).2
      exact ⟨fun i => (x.1 i).2,Finset.mem_univ _,rfl⟩
    · intro c _
      simp [src, sector_apply, hcoeff, k, a₀, d₀]
  rw [sum, ← Finset.mul_sum, ← Fintype.prod_sum (fun i c => A (y.1 i,c) * D (y.1 i,c) (z i))]
  simp_rw [hdecode]
  rw [Finset.prod_ite_zero]
  by_cases h : ∀ i ∈ Finset.univ, g (y.1 i) = (z i).val
  · have e : mark y = z := funext fun i => Subtype.ext (h i (Finset.mem_univ i))
    rw [ite_eq_left h, ← e, show (y,mark y) = j y from rfl, View.push_injective _ ji]
    simp
  · have nz : (y,z) ∉ Set.range j := by
      rintro ⟨x,hx⟩
      obtain rfl : x = y := congrArg Prod.fst hx
      obtain rfl : mark x = z := congrArg Prod.snd hx
      exact h fun i _ => rfl
    rw [ite_eq_right h, mul_zero, View.push_of_notMem _ _ nz]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
