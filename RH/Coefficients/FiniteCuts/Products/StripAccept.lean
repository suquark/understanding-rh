import RH.Coefficients.FiniteCuts.Products.StripRead

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Tables Scene
noncomputable section

abbrev LimitSet := ℝ → Set Plane
def low (f : PL) (t : ℝ) : Set Plane := {z | f z ≤ 7*t/8}

variable {R I X : Type} [CommRing R] {T : Catalogue R I X}
    {m i : ℕ} {lines : ℕ → Line} {f : I → R} {A : LimitSet}

/-- Original profiles, restricted to the label map of each receiving table. -/
def Given (T : Catalogue R I X) (i : ℕ) (f : I → R) (A : LimitSet) :=
  ∀ v : Receiver T, ∃ g : PL, v.U.Tag T.p i (Signal.C (f ∘ v.c)) g ∧
    ∀ t z, g z ≤ 7*t/8 → z ∈ A t

theorem Given.entry (T : Catalogue R I X) (j : X) :
    Given T (T.tag j) (T.label j) (low (T.profile j)) :=
  fun v => ⟨_,v.given j,fun _ _ h => h⟩

theorem Given.family {J : Type} (U : Finset J) (g : J → PL)
    (entry : ∀ j ∈ U, Given T i f (low (g j))) :
    ∃ A, Given T i f A ∧ ∀ t z, z ∈ A t → ∀ j ∈ U, g j z ≤ 7*t/8 := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => univ,fun v => ⟨_,.read (.tap (Taps.center _)),fun _ _ _ => trivial⟩,
      by simp⟩
  | @insert j J _ ih =>
    obtain ⟨B,h,w⟩ := ih fun k hk => entry _ (Finset.mem_insert_of_mem hk)
    refine ⟨fun t => B t ∩ low (g j) t, ?_, ?_⟩
    · intro v
      obtain ⟨a,u,l⟩ := h v
      obtain ⟨b,r,q⟩ := entry _ (Finset.mem_insert_self j J) v
      exact ⟨_,u.sup r,fun t z h => ⟨l t z ((max_le_iff.mp h).1),q t z ((max_le_iff.mp h).2)⟩⟩
    intro t z hz k hk
    rcases Finset.mem_insert.mp hk with rfl | hm
    · exact hz.2
    · exact w t z hz.1 k hm

variable {D : Planar.Test R I X} {F : Set Plane}

theorem start (hi : i ≤ m)
    (h : ∃ A, Given D.T i f A ∧ ∀ t ∈ D.K, ∀ z ∈ A t, t⁻¹ • z ∈ F) :
    Test D m lines i (MvPolynomial.C f) F := by
  obtain ⟨A,h,sub⟩ := h
  refine ⟨hi,∅,fun t ht v z _ => ?_⟩
  obtain ⟨w,o,ok⟩ := h v
  rw [labels]
  refine ⟨_,o,fun a ha => le_of_not_gt ?_⟩
  exact fun lt => ha (sub _ ht a (ok _ a lt.le))

theorem band {l r δ : ℝ} {s : Plane → ℝ} (hl : 0 < l) (hr : l ≤ r) (hd : 0 < δ)
    (h : ∀ t ∈ Icc l r, ∀ v : Receiver T, Can v.U (checkAt (Signal.C (f ∘ v.c)) T.p i
      (7*t/8) {z | |t⁻¹ * s z - 1| ≤ δ})) :
    Secured T T.p i f s (Icc l r) := by
  let e := min (δ*l) (l/16)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have width : e ≤ δ*l := min_le_left ..
  have small : e ≤ l/16 := min_le_right ..
  intro v
  refine Can.grid hr he ?_
  intro t ht
  have hp := hl.trans_le ht.1
  apply (h t ht v).map
  rintro Y U j ⟨g,tag,ok⟩
  refine ⟨g,tag,?_⟩
  rintro z ⟨a,b⟩
  have hz : |t⁻¹ * s z - 1| ≤ δ := by
    rw [abs_le]
    have w := mul_le_mul_of_nonneg_left ht.1 hd.le
    constructor
    · rw [le_sub_iff_add_le,le_inv_mul_iff₀ hp]
      linarith only [a,mul_pos hp hd]
    · rw [sub_le_iff_le_add,inv_mul_le_iff₀ hp]
      linarith only [b,width,w]
  exact le_trans (by linarith only [small,b,ht.1,hp]) (ok z hz)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Direct
