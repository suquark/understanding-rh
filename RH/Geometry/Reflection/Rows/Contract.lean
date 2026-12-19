import RH.Geometry.Reflection.Rows.Pin
import RH.Geometry.Reflection.Rows.Widths
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open FiniteMirror.CheckShape
variable {K X I : Type} [Field K] [Fintype X] [Fintype I] {F : Filter (Obj K X → ℝ)}

omit [Fintype X] in
theorem moves (law : Sheet F id) (a b : I → X)
    (h : ∀ i, ∀ᶠ p in F, distTable p (a i) (b i) = 0) :
    ∀ᶠ p in F, p (Raw.label K a (Fin 2)).obj ≤ p (Raw.label K b (Fin 2)).obj := by
  let w (i : I) := (Raw.edge K (a i) (b i) (Fin 2)).obj
  have nz (i) : w i ≠ 0 := Raw.edge_ne _ _ _ _
  have rel : ((Raw.label K b (Fin 2)).obj * ∏ i, w i).Res (Raw.label K a (Fin 2)).obj :=
    relay (shared I (Fin 2) K) (.shared b (Fin 2)) (.shared a (Fin 2))
      (fun i x => x i) a b (fun i _ _ e => e i rfl) (fun i _ _ e => e i rfl)
      (fun _ _ e => funext e)
  have prod (s : Finset I) : (∏ i ∈ s, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => nz k)
  have price (s : Finset I) : ∀ᶠ p in F, p (∏ i ∈ s, w i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using law.one
    | insert i s hmem ih =>
      filter_upwards [law.mul (nz i) (prod s),ih,h i]
        with p e r z
      change p (w i) = 0 at z
      simp only [id_eq] at e
      rw [Finset.prod_insert hmem,e,z,r,add_zero]
  filter_upwards [law.mul (Raw.label_ne K b (Fin 2))
    (prod Finset.univ),law.res rel,price Finset.univ]
    with p u l e
  simp only [id_eq] at u l
  rw [u,e,add_zero] at l
  exact l
theorem label_half [F.NeBot] (law : Sheet F id) (cap : Bounded F)
    (x : X) (y z : I → X) (line : ∀ j, ∀ᶠ p in F, Between (distTable p) x (y j) (z j) (1/2))
    {L H : ℝ} (low : ∀ᶠ p in F, L ≤ p (Raw.label K z (Fin 2)).obj)
    (high : ∀ᶠ p in F, p (Raw.label K y (Fin 2)).obj ≤ H) :
    2*L ≤ H := by
  let i : X → X ⊕ I := Sum.inl
  let j : I → X ⊕ I := Sum.inr
  let a := Sum.elim (@id X) (fun _ : I => x)
  let b := Sum.elim (@id X) y
  obtain ⟨G,live,rules,bd,st,old,price,geo⟩ :=
    geometry i a b (fun _ => rfl) (fun _ => rfl) (1/2) (by constructor <;> norm_num) law cap
  let A : Rows K X := ⟨F,inferInstance,law,cap⟩
  let C : Rows K (X ⊕ I) := ⟨G,live,rules,bd⟩
  have kept : Keeps A i C := preserves_dist old
  have zero (u : I) : ∀ᶠ q in G, distTable q ((i ∘ z) u) (j u) = 0 := by
    apply InsertRows.same (A:=C) (t:=1/2) (x:=i x) (y:=i (y u))
      (sharp_of_settled st) (by constructor <;> norm_num) (kept.between (line u))
    filter_upwards [geo] with q h
    simpa only [a,b,j,Sum.elim_inr,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h.2.1 (j u)
  let cst := i ∘ (a ∘ j)
  have repeated : ∀ᶠ q in G, q (Raw.label K cst (Fin 2)).obj ≤ 0 := by
    have ew : (Raw.edge K (i x) (i x) (Fin 2)).obj.Res (Raw.label K cst (Fin 2)).obj := by
      rw [Raw.edge_label]
      apply Raw.label_drop
      rintro _ ⟨u,rfl⟩
      exact ⟨false,rfl⟩
    filter_upwards [rules.res ew,Unfixed.pseudo rules] with q h e
    exact h.trans_eq (e.self _)
  have lo := old.le (.fixed L) (.var (Raw.label K z (Fin 2)).obj) low
  have hi := old.le (.var (Raw.label K y (Fin 2)).obj) (.fixed H) high
  obtain ⟨q,l,u,m,r,up⟩ := (lo.and (hi.and ((moves rules _ _ zero).and
    (repeated.and (price (Raw.label K j (Fin 2)).obj))))).exists
  simp only [Line.val,Function.comp_apply,←Raw.map_obj,Raw.map_label,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at l u up
  change _ ≤ (1-1/2)*q (Raw.label K cst (Fin 2)).obj +
    1/2*q (Raw.label K (i ∘ y) (Fin 2)).obj at up
  linarith only [l,u,m,r,up]

open scoped RealInnerProductSpace
open Flat.Cap
theorem center_bound (Z : Finset Plane) (h : Z.Nonempty) :
    Flat.width Z ≤ 2 * Flat.width (Z.image center) := by
  have zero : Flat.width {tip} = 0 := by simp
  nth_rw 1 [← zero_add (Flat.width Z), ← zero]
  apply ((planar {tip}).add (planar Z)).compare ((planar _).scale 2)
  intro g
  obtain ⟨x,hx,b⟩ := Finset.exists_mem_eq_sup' h (fun v ↦ ⟪v,g⟫)
  have value : Flat.Cap.support Z g = ⟪x,g⟫ := by
    simp only [Flat.Cap.support,dite_eq_left h,b]
  rw [support_one,value]
  have a := le_support (Finset.mem_image_of_mem center hx) g
  rw [center,real_inner_smul_left,inner_add_left] at a
  linarith only [a]

theorem center_reflected : center reflected = ax (-1/2) := by
  ext i
  fin_cases i <;> norm_num [center, reflected, tip, ax]

variable [DecidableEq X]


/-- Shrink the whole label from the first tip.  Its new planar index
set contains the contracted reflected point. -/
theorem contraction [F.NeBot] (law : Sheet F id) (cap : Bounded F)
    (f : Plane → X) (Y : X) (V : Finset Plane)
    (mid : ∀ᶠ p in F, Between (distTable p) (f tip) Y (f (ax (-1/2))) (1/2))
    (r : ∀ x ∈ V, ∀ᶠ p in F, Reads (distTable p) f {tip, center x, x})
    (w : ∀ᶠ p in F, width p ((centers V).image f) = Flat.width (centers V))
    {M : ℝ} (h : ∀ᶠ p in F, width p (insert Y (V.image f)) ≤ M) :
    Flat.width (insert reflected V) ≤ M := by
  let y : Option V → X := fun i => i.elim Y (fun x => f x.val)
  let z : Option V → X := fun i => i.elim (f (center reflected)) (fun x => f (center x.val))
  have line (i) : ∀ᶠ p in F, Between (distTable p) (f tip) (y i) (z i) (1/2) := by
    cases i with
    | none => simpa only [z,y,Option.elim_none,center_reflected] using mid
    | some x => exact (r _ x.property).mono (fun _ b => center_between b)
  have ran : Set.range z = ↑((centers V).image f) := by
    ext x; simp [centers,z,Option.exists,eq_comm]
  have endpts : Set.range y = ↑(insert Y (V.image f)) := by
    ext x; simp [y,Option.exists,eq_comm]
  refine (center_bound _ (Finset.insert_nonempty reflected V)).trans
    (label_half law cap (f tip) y z line ?_ ?_)
  · filter_upwards [w,label law z _ ran] with p b e
    exact (e.trans b).ge
  · filter_upwards [h,label law y _ endpts] with p b e
    exact e.trans_le b

end FiniteReflection
