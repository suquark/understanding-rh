import RH.Geometry.Reflection.Rows.Star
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
variable {K S : Type} [Field K]

open SingleFlag
variable [DecidableEq S]

def support (p : CheckShape) (v : Plane) :=
  insert tip (insert 0 (insert v (p.old ∪ p.first.biUnion id)))

def support' (p : CheckShape) (v : Plane) :=
  insert tip (insert 0 (insert v (p.second.biUnion id)))

lemma ranges {i j : Plane → S} {p : CheckShape} {v : Plane} {o : S}
    (u : Finset Plane) (w : Finset (Finset Plane)) (k : Plane → S)
    (a : ∀ x ∈ u, k x ∈ p.sites i j o v)
    (b : ∀ x : Slot w, k (place 0 v w x) ∈ p.sites i j o v)
    (x : Slot (insert u w)) : k (place 0 v (insert u w) x) ∈ p.sites i j o v := by
  rcases x with (e|⟨A,y⟩)
  · cases e <;> [exact b (.inl false); exact b (.inl true)]
  rcases Finset.mem_insert.mp A.property with e|m
  · exact a y.val ((Finset.subset_of_eq e) y.property)
  exact b (.inr ⟨⟨A.val,m⟩,y⟩)

def Deny (i j : Plane → S) (W D T : Obj K S) (p : CheckShape) (M : ℝ) :=
    ∀ {X : Type} [Fintype X] [DecidableEq X] {F : Filter (Obj K X → ℝ)} [F.NeBot],
      Sheet F id → Bounded F → Settled F id → ∀ g : S → X,
      (∀ᶠ q in F, Fixed q (Obj.map g W) (Obj.map g D) (Obj.map g T)
        (g ∘ i) (g ∘ j) p.first p.second M) → False

set_option maxHeartbeats 1400000 in
/-- The geometry can refute purchases by testing finite bounded rows.
Only one extra area on either page is used to prove boundedness. -/
theorem force [Finite K] {i j : Plane → S} {W D T : Obj K S}
    (p : CheckShape) (anchor : S) {v : Plane}
    (vw : Placed (p.sites i j anchor v) W)
    (vd : Placed (p.sites i j anchor v) D)
    (vtensor : Placed (p.sites i j anchor v) T)
    (supply : Cover.{u} i j T (p.sites i j anchor v)) (M : ℝ) (cut : ℕ)
    (nw : W ≠ 0) (res : D.Res W) (nu : T ≠ 0)
    (ha : 0 < dist 0 v)
    (eq : Obj.map i (Raw.edge K 0 v (Fin 2)).obj = Obj.map j (Raw.edge K 0 v (Fin 2)).obj)
    (share : i 0 = j 0)
    (off : anchor ∈ (support' p v).image j ∨ T.Res (Raw.edge K anchor (i tip) (Fin 2)).obj)
    (deny : Deny i j W D T p M) :
    Earn.{u} i j W D T M cut := by
  by_contra bad
  let s := p.sites i j anchor v
  let o : s := ⟨anchor,Finset.mem_insert_self ..⟩
  let g := project o
  let A := support p v
  let B := support' p v
  have l : ∀ z ∈ A, i z ∈ s := fun z h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
  have r : ∀ z ∈ B, j z ∈ s := fun z h => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
  obtain ⟨F,ne,law,settle,h⟩ := fix_prices (fun _ he =>
    approximate o (insert A p.first) (insert B p.second)
      (ranges A p.first i l (p.left _ _ _ _))
      (ranges B p.second j r (p.right _ _ _ _))
      vw vd vtensor supply M cut nw res nu ha eq he bad)
  have all (z : s) : z = g anchor ∨ z ∈ A.image (g ∘ i) ∨ z ∈ B.image (g ∘ j) := by
    have e : g z.val = z := by simp [g,project,z.property]
    rw [← e]
    rcases Finset.mem_insert.mp z.property with k|k
    · exact Or.inl (congrArg g k)
    rw [Finset.image_comp,Finset.image_comp]
    exact Or.inr ((Finset.mem_union.mp k).imp (Finset.mem_image_of_mem g)
      (Finset.mem_image_of_mem g))
  have cost : g anchor ∈ B.image (g ∘ j) ∨
      (Obj.map g T).Res (Raw.edge K (g anchor) (g (i tip)) (Fin 2)).obj := by
    rcases off with h|h
    · exact Or.inl (by rw [Finset.image_comp]; exact Finset.mem_image_of_mem _ h)
    right
    simpa only [← Raw.map_obj,Raw.map_edge] using h.map g
  have cap : Bounded F := bounded_pages law
    (Finset.mem_image_of_mem (g ∘ i) (show 0 ∈ A by simp [A,support]))
    (Finset.mem_image_of_mem (g ∘ i) (show tip ∈ A by simp [A,support]))
    (show (g ∘ i) 0 ∈ B.image (g ∘ j) by
      simpa only [Function.comp_apply,share] using
        Finset.mem_image_of_mem (g ∘ j) (show 0 ∈ B by simp [B,support']))
    all cost (h.mono fun _ a => a.2.2.1 _ (Finset.mem_insert_self ..))
    (h.mono fun _ a => a.2.2.2 _ (Finset.mem_insert_self ..)) (h.mono fun _ a => a.1)
  exact deny law cap settle g (h.mono fun _ a => ⟨a.1,a.2.1,
    fun Z m => a.2.2.1 Z (Finset.mem_insert_of_mem m),
    fun Z m => a.2.2.2 Z (Finset.mem_insert_of_mem m)⟩)

end FiniteReflection
