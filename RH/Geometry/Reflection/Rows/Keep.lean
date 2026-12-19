import RH.Geometry.Reflection.Rows.Tests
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
open Capacity
namespace Vertical
variable {X : Type} [DecidableEq X]

variable {Y : Type} [DecidableEq Y] {S : Finset Plane} {R : Finset (Finset Plane)}
    {F : Filter (Obj K X → ℝ)} {G : Filter (Obj K Y → ℝ)} {M : ℝ}
    {f : Plane → X} {i : X → Y} {o : X}

structure Sample (d : Distance X) (w : Finset X → ℝ) (f : Plane → X)
    (o : X) (S : Finset Plane) (R : Finset (Finset Plane)) (M : ℝ) : Prop where
  goal : d o (f tip) ≤ M
  free : w (insert o (S.image f)) ≤ w (S.image f)
  areas : ∀ Z ∈ R, w (Z.image f) = Flat.width Z

def NoGrid (K : Type) [Field K] (S : Finset Plane) (R : Finset (Finset Plane)) (M : ℝ) :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {F : Filter (Obj K X → ℝ)} [F.NeBot],
    Sheet F id → Bounded F → ∀ f : Plane → X, ∀ o : X,
    (∀ᶠ p in F, Sample (distTable p) (width p) f o S R M) → False

omit [DecidableEq X] in
lemma map_width (law : Sheet G id) (i : X → Y) (A : Finset X) :
    ∀ᶠ q in G, q (Obj.map i (textBit K A)) = width q (A.image i) := by
  unfold textBit
  rw [← Raw.map_obj,Raw.map_label]
  exact label law _ _ (by ext x; simp [eq_comm])

lemma transfer (law : Sheet G id) (old : Preserves F i G)
    (s : ∀ᶠ p in F, Sample (distTable p) (width p) f o S R M) :
    ∀ᶠ q in G, Sample (distTable q) (width q) (i ∘ f) (i o) S R M := by
  have goal := old.le (.var (Raw.edge K o (f tip) (Fin 2)).obj) (.fixed M)
    (s.mono fun _ a => a.goal)
  have no := old.le (.var (textBit K (insert o (S.image f)))) (.var (textBit K (S.image f)))
    (s.mono fun _ a => a.free)
  have eq (Z) (m : Z ∈ R) : ∀ᶠ q in G, width q (Z.image (i ∘ f)) = Flat.width Z := by
    let L := Line.var (textBit K (Z.image f))
    let P : Line (Obj K X) := .fixed (Flat.width Z)
    have up := old.le L P (s.mono fun _ a => (a.areas Z m).le)
    have down := old.le P L (s.mono fun _ a => (a.areas Z m).ge)
    filter_upwards [map_width law i (Z.image f),up,down] with q b u v
    rw [Finset.image_comp,← b]
    exact le_antisymm u v
  filter_upwards [goal,no,map_width law i (S.image f),map_width law i (insert o (S.image f)),
    (eventually_all_finset R).mpr eq] with q a b l r z
  refine ⟨?_,?_,z⟩
  · exact (mapped (i:=i) q o (f tip)).symm.trans_le a
  · rw [Finset.image_comp,← Finset.image_insert,← l,← r]
    exact b

/-- For one finite list of tests, add a second copy of every site at
fraction v towards o. On this enlarged set we can impose both square
tests, for t and v, on one and the same row. -/
theorem extend [Fintype X] [F.NeBot] (cat : Curvature K)
    (law : Sheet F id) (cap : Bounded F)
    (s : ∀ᶠ p in F, Sample (distTable p) (width p) f o S R M)
    {t e : ℝ} (ht : t ∈ Set.Icc 0 1) (he : 0 < e)
    {v : ℚ} (hv : v ∈ Set.Icc 0 1) :
    ∃ (d : Distance (X ⊕ X)) (w : Finset (X ⊕ X) → ℝ),
      Good d w ∧ Sample d w (Sum.inl ∘ f) (Sum.inl o) S R M ∧
      Tested d t e ∧ Tested d v e ∧
      ∀ x, Between d (Sum.inl x) (Sum.inl o) (Sum.inr x) v := by
  let i : X → X ⊕ X := Sum.inl
  let a := Sum.elim (@id X) (@id X)
  let b := Sum.elim (@id X) (fun _ : X => o)
  obtain ⟨G,ne,rules,bd,st,old,_,geo⟩ :=
    geometry i a b (fun _ => rfl) (fun _ => rfl) v hv law cap
  let A : Rows K (X ⊕ X) := ⟨G,ne,rules,bd⟩
  have pos : (v:ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast hv.1,by exact_mod_cast hv.2⟩
  obtain ⟨q,h,j,k,u,l⟩ := ((good rules bd st).and
    ((transfer rules old s).and ((test cat A ht he).and ((test cat A pos he).and geo)))).exists
  exact ⟨_,_,h,j,k,u,fun x => l.2.1 (.inr x)⟩

end Vertical
end FiniteReflection
