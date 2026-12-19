import RH.Geometry.Reflection.Rows.Grid
import RH.Geometry.Reflection.Comparisons.FitMul
import RH.Geometry.Reflection.Rows.Statements
import RH.Geometry.Reflection.Geometry.CapacityContraction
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
open Capacity Twist AffineRows
open ShortMirror.Grid (Added)
variable [Finite K] {S : Finset Plane}

set_option maxHeartbeats 1500000 in
theorem finite_separation (cat : Vertical.Curvature K)
    (hs : Controls S) (M : ℝ) (hm : 0 ≤ M) (cut : ℕ)
    (bad : M < 1) : Added.{u} K S M cut := by
  obtain ⟨r,δ,t,ε,n,deny⟩ := Vertical.grid cat hs M hm bad
  let F := requests S r δ t ε n
  let p := CheckShape.grid S r δ t ε n
  let live := p.sites some some none tip
  let plus := Option.map (Subtype.val : S → Plane)
  let D := (Raw.label K plus (Fin 2)).obj
  let T := (Raw.edge K none (some tip) (Fin 2)).obj
  have Tne : T ≠ 0 := Raw.edge_ne _ _ _ _
  let old := (Raw.label K (Subtype.val : S → Plane) (Fin 2)).obj
  have no : old ≠ 0 := Raw.label_ne _ _ _
  let W := Obj.map some old
  have nw : W ≠ 0 := by simpa [W] using no
  have res : D.Res W := by
    unfold W old
    rw [← Raw.map_obj, Raw.map_label]
    exact Raw.label_drop _ (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)
  have supply : Cover.{u} some some T live := by
    refine ShortMirror.feed.{u} Tne tip rfl id (fun _ => none) (fun x => if x.isSome then 0 else 1) ?_
    rintro (_|x) _
    · exact Or.inr (Or.inr (by simp [T]; exact .refl _))
    · exact Or.inl ⟨x,rfl,rfl⟩
  have pos : 0 < dist (0:Plane) tip := by simp
  suffices Earn.{u} some some W D T M cut by
    obtain ⟨σ,hσ,_,x,y,z,t,nx,ny,nz,nt,k,n,_,hn,r,profit⟩ := this
    refine ⟨x*z*old^k,y*t,mul_ne_zero (mul_ne_zero nx nz) (pow_ne_zero k no),k,n,hn,?_,?_⟩
    · simpa only [W,map_pow,map_mul,mul_assoc,mul_comm,mul_left_comm] using r
    intro Ω G J
    filter_upwards [profit J,J.score_mul (mul_ne_zero nx nz) (pow_ne_zero k no),
      J.score_mul nx nz,J.score_mul ny nt,J.score_pow no k,J.score_label S]
      with a high hxz hx hz hp hl
    change J.score a old = _ at hl
    rw [hxz,hx,hz,hp,hl]
    linarith only [high,mul_nonneg (Nat.cast_nonneg k) hσ.le]
  have keep (a : S) : some a.val ∈ live := p.source some some none tip _ a.property
  have vw : FiniteMirror.Placed live W := by
    unfold W old
    rw [← Raw.map_obj,Raw.map_label]
    exact FiniteMirror.Placed.label _ _ keep
  have vd : FiniteMirror.Placed live D := by
    refine FiniteMirror.Placed.label _ _ ?_
    rintro (_ | x)
    · exact Finset.mem_insert_self ..
    · exact keep x
  have vt : FiniteMirror.Placed live T := FiniteMirror.Placed.edge _ _ (Finset.mem_insert_self ..)
    (p.left some some none tip (.inl true))
  refine force p none vw vd vt supply M cut nw res Tne pos rfl rfl (Or.inr (.refl _)) ?_
  intro X _ _ G _ law cap _ g req
  let f := g ∘ some
  have heq : Set.range (g ∘ plus) = ↑(insert (g none) (S.image f)) := by
    ext x
    simp [plus,Option.exists,f,eq_comm]
  have hir : Set.range (g ∘ some ∘ (Subtype.val : S → Plane)) = ↑(S.image f) := by
    ext x; simp [f,eq_comm]
  refine deny law cap f (g none) ?_
  filter_upwards [req,label law _ _ heq,label law _ _ hir] with q a l h
  refine ⟨?_,?_,a.2.2.1⟩
  · have hu := a.1
    unfold T at hu
    rw [← Raw.map_obj,Raw.map_edge] at hu
    exact hu
  · have gap := a.2.1
    unfold D W old at gap
    rw [← Raw.map_obj,Raw.map_label,← Raw.map_obj,Raw.map_label,
      ← Raw.map_obj,Raw.map_label,l,h] at gap
    exact gap

/-- The single-site restriction, with a single matrix witnessing
    the strict gap on every admissible family of finite readings. -/
theorem rows (cat : Vertical.Curvature K)
    (hS : Controls S)
    {M : ℝ} (pos : 0 ≤ M) (small : M < 1) (cut : ℕ) :
    ∃ b : ℕ, cut < b ∧ ∃ (j : ℕ) (v : Word j → Word b → K) (s w : Obj K Plane),
      s ≠ 0 ∧ (w * cv S v).Res s ∧
      ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ a in G,
        J.score a w + Flat.width S * bits (Word j) + b*M < J.score a s := by
  obtain ⟨x,y,hx,c,b,hb,res,profit⟩ := finite_separation cat hS M pos cut small
  rw [Raw.label_pow, Raw.edge_pow] at res
  obtain ⟨v,hv⟩ := Capacity.contract S _ _ res
  rw [← cv_eq_controlled] at hv
  refine ⟨b,hb,c,v,x,y,hx,hv,?_⟩
  intro Ω G J
  filter_upwards [profit J] with q hq
  simpa only [Word,bits_fun,bits_two,Nat.card_fin,mul_one,one_mul,mul_comm (c:ℝ)] using hq


end FiniteReflection
