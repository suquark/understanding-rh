import RH.Geometry.Reflection.Comparisons.FitCoupons
import RH.Geometry.Reflection.Lanes.GateSum
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open scoped Classical
open Filter Topology
noncomputable section
namespace ShortMirror
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
variable {K S : Type} [Field K]

open Arith Envelope TensorRate
variable {D : Type} [Fintype D] [Nonempty D] [Fintype S] [Nonempty S]
/-- Tag the local coordinates by their summand and pad with zero.
The resulting direct sum dominates every input and has the required score. -/
lemma scored_join (g : S → Plane) (x : D → Obj K S) :
    ∃ z : Obj K S, (∀ j, z.Res (x j)) ∧
    ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ a in G, ∃ j,
      J.score a (Obj.map g z) ≤ J.score a (Obj.map g (x j)) +
       Nat.clog 2 (Fintype.card D) * Flat.width (Finset.univ.image g) := by
  choose a hx using fun j => (x j).exists_rep
  let : ∀ j, Fintype (a j).X := fun _ => Fintype.ofFinite _
  let Y := fun s : S => Σ j : D, (a j).lay.Leg s
  let L : Layout S (∀ s, Y s) := cart Y
  let put (j : D) (i : (a j).X) (s : S) : Y s := ⟨j,(a j).lay.coord s i⟩
  let v (j : D) (w : ∀ s, Y s) := ∑ i, if put j i = w then (a j).val i else 0
  have tag (j : D) (w : ∀ s, Y s) (h : v j w ≠ 0) (s : S) : (w s).1 = j := by
    by_contra h'
    exact h (Finset.sum_eq_zero fun i _ => ite_eq_right
      (fun e => h' (congrArg Sigma.fst (congrFun e s).symm)))
  have read : ∀ s, Reads L v s := by
    intro s i j u w hu hw e
    exact (tag i u hu s).symm.trans ((congrArg Sigma.fst (e s rfl)).trans (tag j w hw s))
  have pad (j) : (x j).Res (Raw.of L (v j)).obj ∧ (Raw.of L (v j)).obj.Res (x j) := by
    rw [← hx j]
    have same (s : S) (i k : (a j).X) : put j i s = put j k s ↔ (a j).lay.rel s i k := by
      rw [← (a j).lay.coord_eq_iff]
      exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2,
        congrArg (fun z => (⟨j,z⟩ : Y s))⟩
    have loc : (a j).lay.Local L (put j) := by
      intro s i k h r hr
      subst r
      exact (same s i k).mpr h
    have inj : Function.Injective (put j) := fun i k h =>
      (a j).lay.separate fun s => (same s i k).mp (congrFun h _)
    refine pad_table loc inj ?_ ?_
    · intro u
      simp [v,inj.eq_iff]
    · intro u absent
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => absent ⟨i,e⟩)
  refine ⟨(Raw.of L (∑ j, v j)).obj,?_,?_⟩
  · intro i
    let u (j : D) := if j = i then v i else 0
    have h : ∀ j, L.Res (v j) L (u j) := by
      intro j
      unfold u
      split
      · subst j
        exact Obj.res_obj.mp (Obj.Res.refl (Raw.of L (v i)).obj)
      · exact Obj.res_obj.mp (show (Raw.of L (v j)).obj.Res (Raw.of L 0).obj by
          rw [(Raw.obj_zero (r:=Raw.of _ 0)).mpr rfl]
          exact .zero _)
    exact (Obj.res_obj.mpr ((reads_res v read _).mpr
      ⟨u,h,by simp [u]⟩)).trans (pad i).2

  intro Ω G J
  let s := Finset.univ.image g
  have hs : s.Nonempty := Finset.univ_nonempty.image g
  have sub : (L.map g).supp ⊆ s := by
    rw [Layout.supp_map]
    exact fun _ ⟨i,_,h⟩ => h ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
  have each (j : D) := J.score_res ((pad j).1.map g)
  filter_upwards [J.score_sum hs (L.map g) sub v,
    eventually_all.mpr each] with u ⟨j,bill0⟩ e
  refine ⟨j,?_⟩
  have hj := e j
  rw [← Raw.map_obj] at hj ⊢
  exact bill0.trans (add_le_add hj le_rfl)

end ShortMirror
