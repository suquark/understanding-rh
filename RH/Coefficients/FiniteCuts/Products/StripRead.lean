import RH.Coefficients.FiniteCuts.Products.StripDirect
import RH.Coefficients.FiniteCuts.Tables.Narrow

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Tables Scene
noncomputable section

variable {R I X : Type} [CommRing R]
    {T : Planar.Test R I X} {m i j : ℕ} {lines : ℕ → Line}
    {x y : Form R I} {A B C D F : Set Plane}

def atScale (t : ℝ) (A : Set Plane) := {z : Plane | t⁻¹ • z ∈ A}

/-- A common finite list of cuts works at every permitted scale.
The zero index means an ordinary read. Positive indices count the gains. -/
def Test (T : Planar.Test R I X) (m : ℕ) (lines : ℕ → Line)
    (i : ℕ) (x : Form R I) (A : Set Plane) :=
  i ≤ m ∧ ∃ N : Finset (Key R I), ∀ (t : ℝ) (e : t ∈ T.K) (v : Receiver T.T)
    (z : Key R I → Signal R v.M v.vars), Ready v.U v.c T.T.p lines (T.pos t e) z N →
    On v.U T.T.p i (7*t/8) (atScale t A)ᶜ (evaluate v.c z x)

namespace Test

theorem zero (h : i ≤ m) : Test T m lines i 0 A := by
  refine ⟨h,∅,fun t e H z _ => ?_⟩
  rw [map_zero]
  exact On.const Tag.zero

theorem weak (hx : Test T m lines i x A) (sub : A ⊆ F) :
    Test T m lines i x F := by
  obtain ⟨hi,N,u⟩ := hx
  exact ⟨hi,N,fun t e H z r => (u t e H z r).mono (fun _ hz hn => hz (sub hn))⟩

theorem lower (hx : Test T m lines i x A) (pos : 0 < j) (hi : j ≤ i) :
    Test T m lines j x A := by
  obtain ⟨h,N,u⟩ := hx
  exact ⟨hi.trans h,N,fun t e H z r => (u t e H z r).lower pos hi⟩

theorem ordinary (hx : Test T m lines 0 x A) (hi : j ≤ m) :
    Test T m lines j x A := by
  obtain ⟨_,N,u⟩ := hx
  exact ⟨hi,N,fun t e H z r => (u t e H z r).ordinary j⟩

theorem neg (hx : Test T m lines i x A) : Test T m lines i (-x) A := by
  obtain ⟨hi,N,u⟩ := hx
  refine ⟨hi,N,fun t e H z r => ?_⟩
  rw [map_neg]
  exact (u t e H z r).neg

theorem add (hx : Test T m lines i x A) (hy : Test T m lines i y A) :
    Test T m lines i (x+y) A := by
  obtain ⟨hi,N,u⟩ := hx
  obtain ⟨_,M,v⟩ := hy
  refine ⟨hi,N ∪ M,fun t e H z r => ?_⟩
  rw [map_add]
  exact (u t e H z (r.previous Finset.subset_union_left)).add
    (v t e H z (r.previous Finset.subset_union_right))

theorem meet (hx : Test T m lines i x A) (hy : Test T m lines i x B)
    (sub : A ∩ B ⊆ F) : Test T m lines i x F := by
  obtain ⟨hi,N,u⟩ := hx
  obtain ⟨_,M,v⟩ := hy
  refine ⟨hi,N ∪ M,fun t e H z r => ?_⟩
  apply ((u t e H z (r.previous Finset.subset_union_left)).union
    (v t e H z (r.previous Finset.subset_union_right))).mono
  exact fun _ hz => or_iff_not_imp_left.mpr fun ha hb => hz (sub ⟨not_not.mp ha,hb⟩)

theorem product (hi : i+j ≤ m) (ax : Test T m lines 0 x A) (ay : Test T m lines 0 y B)
    (lx : Test T m lines i x C) (ly : Test T m lines j y D)
    (back : ∀ l ∈ A, ∀ r ∈ B, (l ∈ C ∨ r ∈ D) → l+r ∈ F) :
    Test T m lines (i+j) (x*y) F := by
  obtain ⟨_,N,u⟩ := ax
  obtain ⟨_,M,v⟩ := ay
  obtain ⟨_,K,w⟩ := lx
  obtain ⟨_,L,s⟩ := ly
  refine ⟨hi,(N ∪ M) ∪ (K ∪ L),fun t e H z r => ?_⟩
  rw [map_mul]
  refine step (centered r.centered x) (centered r.centered y)
    (u t e H z (r.previous (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))) (v t e H z (r.previous (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
    (w t e H z (r.previous (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))) (s t e H z (r.previous (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))) ?_
  intro l hl a ha ex
  change t⁻¹ • (l+a) ∈ F
  rw [smul_add]
  exact back _ hl _ ha ex

theorem coarse (ax : Test T m lines i x A) (ay : Test T m lines 0 y B)
    (back : ∀ l ∈ A, ∀ r ∈ B, l+r ∈ F) : Test T m lines i (x*y) F := by
  obtain ⟨hi,N,u⟩ := ax
  obtain ⟨_,M,v⟩ := ay
  refine ⟨hi,N ∪ M,fun t e H z r => ?_⟩
  rw [map_mul]
  refine Direct.scale (centered r.centered x) (centered r.centered y)
    (u t e H z (r.previous Finset.subset_union_left)) (v t e H z (r.previous Finset.subset_union_right)) ?_
  intro l hl a ha
  change t⁻¹ • (l+a) ∈ F
  rw [smul_add]
  exact back _ hl _ ha

theorem slice {d : ℕ → Line} {f : I → R} (hx : Test T m d i (MvPolynomial.C f) A) (c : ℕ) :
    Test T m d i (takeLeft R I c f) {z | z ∈ A ∧ z 0 ≤ (d c).val} ∧
    Test T m d i (takeRight R I c f) {z | z ∈ A ∧ (d c).val ≤ z 0} := by
  obtain ⟨hi,N,u⟩ := hx
  have both (t : ℝ) (e : t ∈ T.K) (v : Receiver T.T) (z : Key R I → Signal R v.M v.vars)
      (r : Ready v.U v.c T.T.p d (T.pos t e) z (insert (c,f) N)) :
      On v.U T.T.p i (7*t/8) (atScale t {z | z ∈ A ∧ z 0 ≤ (d c).val})ᶜ
         (evaluate v.c z (takeLeft R I c f)) ∧
      On v.U T.T.p i (7*t/8) (atScale t {z | z ∈ A ∧ (d c).val ≤ z 0})ᶜ
         (evaluate v.c z (takeRight R I c f)) := by
    have half := r.query (c,f) (Finset.mem_insert_self ..)
    have old := u t e v z (r.previous (Finset.subset_insert ..))
    rw [labels] at old
    have kept := half.pass old
    have axis (a : Plane) : ⟪(line (T.pos t e) (d c)).u,a⟫ = a 0 := by
      simp [line,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    have edge : (line (T.pos t e) (d c)).b = t*(d c).val := rfl
    have hz : evaluate v.c z (takeRight R I c f) = z (c,f) := MvPolynomial.aevalTower_X ..
    rw [takeLeft,map_sub,labels,hz]
    constructor
    · apply (kept.1.union (half.lo.ordinary i)).mono
      intro a ha
      exact or_iff_not_imp_right.mpr fun hh hv => ha ⟨hv,by
        have p : ⟪(line (T.pos t e) (d c)).u,a⟫ < (line (T.pos t e) (d c)).b :=
          not_not.mp hh
        rw [axis,edge] at p
        change t⁻¹ * a 0 ≤ (d c).val
        rw [inv_mul_le_iff₀ (T.pos _ e)]
        exact p.le⟩
    · apply (kept.2.union (half.hi.ordinary i)).mono
      intro a ha
      exact or_iff_not_imp_right.mpr fun hh hv => ha ⟨hv,by
        have p : (line (T.pos t e) (d c)).b < ⟪(line (T.pos t e) (d c)).u,a⟫ :=
          not_not.mp hh
        rw [axis,edge] at p
        change (d c).val ≤ t⁻¹ * a 0
        rw [le_inv_mul_iff₀ (T.pos _ e)]
        exact p.le⟩
  exact ⟨⟨hi,_,fun t e v z r => (both t e v z r).1⟩,
    ⟨hi,_,fun t e v z r => (both t e v z r).2⟩⟩

theorem output {f : I → R} (hx : Test T m lines i (MvPolynomial.C f) A)
    (v : Receiver T.T) {t G : ℝ} (ht : t ∈ T.K) (g : G ≤ 7*t/8) :
    Can v.U (checkAt (Signal.C (f ∘ v.c)) T.T.p i G (atScale t A)ᶜ) := by
  obtain ⟨N,w⟩ := hx.2
  intro Y U k emb ε he
  obtain ⟨Z,V,j,z,path,r⟩ := supply U v.c T.T.p lines (T.pos t ht) N he
  have ok : On V T.T.p i (7*t/8) (atScale t A)ᶜ (evaluate v.c z (MvPolynomial.C f)) :=
    w t ht ((v.extend emb).extend path.embeds) z r
  rw [labels] at ok
  refine ⟨_,_,_,path,?_⟩
  change On _ _ _ _ _ (Signal.rename _ (Signal.C _))
  rw [Signal.rename_C]
  obtain ⟨f,hf,over⟩ := ok
  exact ⟨f,hf,fun a ha => g.trans (over a ha)⟩

end Test
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct
