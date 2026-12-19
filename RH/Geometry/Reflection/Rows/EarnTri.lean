import RH.Geometry.Reflection.Rows.Contract
import RH.Geometry.Reflection.Comparisons.FitMul
import RH.Geometry.Reflection.Rows.Statements
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open FiniteMirror.CheckShape
variable {X : Type} [Fintype X] [DecidableEq X] {F : Filter (Obj K X → ℝ)}

open SingleFlag
variable [Finite K] {V S : Finset Plane} {T l M : ℝ}

set_option maxHeartbeats 1800000 in
theorem earn_reflected (hc : Contacts S) (posK : 0 < bits K)
    (gap : M < Flat.width (insert reflected V) * bits K) :
    ShortMirror.Tri.Paid.{u} (Raw.label K (sites V S) K).obj M := by
  let b := ax (-1/2)
  have ho := hc.1
  have hb : b ∈ S := hc.2
  have pos : 0 < dist 0 b := by
    norm_num [b,ax,EuclideanSpace.norm_eq,Fin.sum_univ_two,div_pow]
  let := Fintype.ofFinite K
  let u := (Raw.label K (Twist.double (Subtype.val : V → Plane) revealSite S) K).obj
  have hu : u ≠ 0 := Raw.label_ne _ _ _
  let H := groups V
  let B := rays
  let p := CheckShape.mirror V
  let s := p.sites (page1 S) (page2 S) (page2 S revealSite) b
  have : Nonempty ↥S := ⟨⟨0,ho⟩⟩
  let W := (Raw.edge K (page1 S tip) (page2 S tip) (Fin 2)).obj
  have Wne : W ≠ 0 := Raw.edge_ne _ _ _ _
  let C := (Raw.edge K (0:Plane) b (Fin 2)).obj
  have eq : Obj.map (page1 S) C = Obj.map (page2 S) C := by
    unfold C
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, page_eq ho, page_eq hb]
  have shared := page_eq ho
  let E := (Raw.edge K tip 0 (Fin 2)).obj
  let F₂ := (Raw.edge K 0 tip (Fin 2)).obj
  have ne : E ≠ 0 := Raw.edge_ne _ _ _ _
  have nf' : F₂ ≠ 0 := Raw.edge_ne _ _ _ _
  let D := Obj.map (page1 S) E * Obj.map (page2 S) F₂
  have res : D.Res W := by
    unfold D E F₂
    rw [← Raw.map_obj, Raw.map_edge, ← Raw.map_obj, Raw.map_edge, shared]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.wiring.join ..
  have supply : Cover.{u} (page1 S) (page2 S) u s := by
    refine ShortMirror.feed.{u} hu 0 shared (Sum.elim some (fun _ => none)) (Sum.elim (fun _ => none) (some ∘ Subtype.val))
      (fun _ => 0) ?_
    rintro (x|x) _
    · exact Or.inl ⟨x,rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨x.val,rfl,(page2_of_notMem x.property).symm⟩)
  have vu : FiniteMirror.Placed s u := by
    refine FiniteMirror.Placed.label _ _ ?_
    rintro (_|y)
    · exact Finset.mem_insert_self ..
    · exact p.source _ _ _ _ y.val y.property
  have early : page1 S tip ∈ s := p.firstTip _ _ _ _
  have late : page2 S tip ∈ s := p.secondTip _ _ _ _
  have vw : FiniteMirror.Placed s W := FiniteMirror.Placed.edge _ _ early late
  have vd : FiniteMirror.Placed s D := by
    unfold D E F₂
    rw [← Raw.map_obj,Raw.map_edge,← Raw.map_obj,Raw.map_edge]
    exact (FiniteMirror.Placed.edge _ _ early (p.left _ _ _ _ (.inl false))).mul
      (FiniteMirror.Placed.edge _ _ (p.right _ _ _ _ (.inl false)) late)
  have visit : page2 S revealSite ∈ (support' p b).image (page2 S) := by
    apply Finset.mem_image_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    refine Finset.mem_biUnion.mpr ⟨{revealSite,ax (-1/2)},?_,by simp⟩
    exact Finset.mem_biUnion.mpr ⟨{revealSite,ax (-1/2)},by simp [rays],
      Finset.mem_image.mpr ⟨(revealSite,ax (-1/2)),by simp,rfl⟩⟩
  refine force p (page2 S revealSite) vw vd vu supply M 0 Wne res hu pos eq shared
    (Or.inl visit) ?_
  intro X _ _ F _ law cap st g req
  let f := g ∘ page1 S
  let h := g ∘ page2 S
  have range : Set.range (g ∘ Twist.double (Subtype.val : V → Plane) revealSite S) =
        ↑(insert (h revealSite) (V.image f)) := by
    ext x; simp [f,h,Twist.double,Option.exists,eq_comm]
  have target : ∀ᶠ q in F, width q (insert (h revealSite) (V.image f)) * bits K ≤ M := by
    filter_upwards [req,valued law cap st _ K _ range] with q a e
    have cost := a.1
    unfold u at cost
    rw [← Raw.map_obj, Raw.map_label,e] at cost
    exact cost
  have pinch : ∀ᶠ q in F, distTable q (f tip) (f 0) + distTable q (h 0) (h tip) ≤
        distTable q (f tip) (h tip) := by
    filter_upwards [req,law.mul (Raw.edge_ne K (f tip) (f 0) (Fin 2))
      (Raw.edge_ne K (h 0) (h tip) (Fin 2))] with q a e
    have pin := a.2.1
    unfold D W E F₂ at pin
    rw [map_mul,Obj.map_map,Obj.map_map,← Raw.map_obj,← Raw.map_obj,← Raw.map_obj,
      Raw.map_edge,Raw.map_edge,Raw.map_edge] at pin
    exact e.symm.trans_le pin
  have lft : ∀ᶠ q in F, ∀ Z ∈ H, Reads (distTable q) f Z := by
    refine (eventually_all_finset H).mpr fun Z m => read_pairs law f Z ?_
    exact req.mono fun _ a d hd => a.2.2.1 d
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨Z,m,hd⟩))
  have rgt : ∀ᶠ q in F, ∀ Z ∈ B, Reads (distTable q) h Z := by
    refine (eventually_all_finset B).mpr fun Z m => read_pairs law h Z ?_
    exact req.mono fun _ a d hd => a.2.2.2 d (Finset.mem_biUnion.mpr ⟨Z,m,hd⟩)
  have mid := reflected_midpoint law cap st f h (congrArg g (page_eq ho))
    (congrArg g (page_eq hb)) pinch lft rgt
  have limit : Flat.width (insert reflected V) ≤ M / bits K := by
    refine contraction law cap f (h revealSite) V mid (fun x hx => ?_)
      (req.mono fun _ a => a.2.2.1 _ (Finset.mem_insert_self ..))
      (target.mono fun _ t => (le_div_iff₀ posK).mpr t)
    exact lft.mono fun _ q => q _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hx)))
  exact gap.not_ge ((le_div_iff₀ posK).mp limit)

lemma in_hull (h : MirrorData T l V S) :
    Flat.width (mirrorTriangle T l) ≤ Flat.width (insert reflected V) := by
  apply (Flat.Cap.planar _).compare (Flat.Cap.planar _)
  intro g
  have nz : (mirrorTriangle T l).Nonempty := Finset.insert_nonempty ..
  rw [Flat.Cap.support,dite_eq_left nz]
  apply Finset.sup'_le
  intro x hx
  exact Flat.Cap.le_support (show x ∈ insert reflected V from by
        simp only [mirrorTriangle,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem h.bottom
        · exact Finset.mem_insert_of_mem h.top) g

end FiniteReflection
