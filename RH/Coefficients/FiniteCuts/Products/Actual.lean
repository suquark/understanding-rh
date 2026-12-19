module
public import RH.Coefficients.FiniteCuts.Products.Apply
public import RH.Bounds.PrimePowers.Transfer.Wall
public import RH.Bounds.PrimePowers.Gain.Path

/-! Use the ordinary RH project's mask constructor. No assumptions on the
existence of a cut operator or on a convergent sequence of failed tests. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Transfer

def orient (w : Plane × ℝ) : Cut :=
  if h : 0 < w.2 then ⟨w.1, w.2, h⟩
  else if k : w.2 < 0 then ⟨-w.1, -w.2, neg_pos.mpr k⟩
  else ⟨0,1,one_pos⟩

def cuts (l : List (Plane × ℝ)) : Finset Cut := (l.map orient).toFinset

def cells (C : Finset Cut) (s : Region C) := inside s.val

theorem same_side (C : Finset Cut) {s : Region C} {x y : Plane}
    (hx : x ∈ cells C s) (hy : y ∈ cells C s) (c : Cut) (h : c ∈ C) :
    (⟪c.u,x⟫ ≤ c.b ∧ ⟪c.u,y⟫ ≤ c.b) ∨ (c.b ≤ ⟪c.u,x⟫ ∧ c.b ≤ ⟪c.u,y⟫) := by
  exact Fits.close (P:=x) (Q:=y) (s:=s.val) hx hy c h

theorem respects {l : List (Plane × ℝ)} (hn : ∀ w ∈ l, w.2 ≠ 0) :
    RegionFormula.Respects (cells (cuts l)) l := by
  intro w hw s x hx y hy hlt
  have hm : orient w ∈ cuts l := List.mem_toFinset.mpr (List.mem_map_of_mem hw)
  have h := same_side _ hx hy _ hm
  rcases (hn w hw).lt_or_gt with k | k
  · simp only [orient, not_lt.mpr k.le, ↓reduceDIte, k, inner_neg_left, neg_le_neg_iff] at h
    exact h.elim (fun p => (hlt.not_ge p.1).elim) And.right
  · simp only [orient, k, ↓reduceDIte] at h
    exact h.elim And.right (fun p => (hlt.not_ge p.1).elim)

variable {R L X Y : Type} [CommRing R] {C : Finset Cut} {T : Bose R L X} {U : Bose R L Y}
    {G H : ℝ} {p a b : ℕ} {x y : Signal R L X}

theorem from_resolution {u : Region C → Signal R L X}
    (h : Resolution T H x u) (hg : G ≤ H) : Split T G (cells C) x u := by
  refine ⟨h.sum, ?_, ?_⟩
  · intro s t ne
    exact disjoint_left.mpr fun _ hs ht => ne (Subtype.ext (Fits.unique ht hs))
  · intro s
    have loc := h.loc s
    obtain ⟨f,hf,nn,q⟩ := loc.witness
    refine ⟨⟨f,hf,nn,?_⟩, ?_⟩
    · intro z hz
      apply q z
      exact hz.le.trans hg
    · intro away
      refine loc.vanishes fun eq => away ?_
      change Fits s.val 0
      rw [eq]
      exact fits_zero

theorem On.rename {i : ℕ} {A : Set Plane} {f : X → Y}
    (h : On T p i G A x) (emb : T.Embeds U f) :
    On U p i G A (Signal.rename f x) := by
  obtain ⟨g,hg,above⟩ := h
  exact ⟨g,emb.tag hg,above⟩

theorem install {ε : ℝ} (W : WallMask C G) (tap : T.Taps x 0)
    (cost : ∀ t, 0 < t → quote t W.M.profile⁺ ≤ ε) :
    ∃ (Z : Type) (V : Bose R L Z) (j : X → Z) (u : Region C → Signal R L Z),
      T.Path V j ε ∧ Resolution V G (Signal.rename j x) u := by
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap tap
  have h : T.Path (T.mask W.M x) Sum.inl ε := by
    refine .mask W.M hr W.neg ?_
    simpa using! cost
  have q := W.resolve (T.applied_mask W.M _) (h.embeds.taps tap)
  exact ⟨_,_,_,_,h,q⟩

/-- The total price of the two masks may be prescribed in advance. -/
theorem realize {ε e : ℝ} (r : Request) (he : 0 < e) (hg : 0 < G) (hp : 0 < ε)
    (tx : T.Taps x 0) (ty : T.Taps y 0)
    (ax : On T p (a+b) G (r.left.area 0)ᶜ x)
    (ay : On T p (a+b) G (r.right.area 0)ᶜ y)
    (lx : On T p a G (r.lowLeft.area 0)ᶜ x)
    (ly : On T p b G (r.lowRight.area 0)ᶜ y) :
    ∃ (Z : Type) (V : Bose R L Z) (j : X → Z),
      T.Path V j ε ∧ On V p (a+b) G (r.output e)ᶜ (Signal.rename j (x*y)) := by
  let D := cuts (r.lines e)
  have : Nonempty D := by
    have h : (r.axis1, RegionFormula.move 0 e) ∈ r.lines e := by
      simp [Request.lines, Request.center, RegionFormula.small, RegionFormula.walls]
    exact ⟨⟨_, List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩⟩
  obtain ⟨W, -, cost⟩ := WallMask.priced (C := D) hg (half_pos hp)
  obtain ⟨Y₁,U₁,j₁,u₁,h₁,hu₁⟩ := install W tx cost
  obtain ⟨Y₂,U₂,j₂,u₂,h₂,hu₂⟩ := install W (h₁.embeds.taps ty) cost
  have path := h₁.trans h₂
  rw [add_halves] at path
  refine ⟨_,_,_,path,?_⟩
  have h₃ := hu₁.embeds h₂.embeds
  rw [Signal.rename_rename] at h₃ hu₂
  rw [map_mul]
  exact r.apply he hg (respects (r.good he)) (from_resolution h₃ le_rfl)
    (from_resolution hu₂ le_rfl) (ax.rename path.embeds) (ay.rename path.embeds)
    (lx.rename path.embeds) (ly.rename path.embeds)



end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
