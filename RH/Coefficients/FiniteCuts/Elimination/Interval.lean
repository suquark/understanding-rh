module
public import RH.Coefficients.FiniteCuts.Elimination.Uniform

/-! One finite program for the whole band. All points on its vertical
lines are tested, and the final certificate has a uniform positive gap. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ} {A B C D : LimitSet}

def above (x : Signal R L X) (p a : ℕ) (s : Plane → ℝ) (K : Set ℝ) (η : ℝ) : Goal R L X where
  holds V i := ∃ (f : PL), V.Tag p a (Signal.rename i x) f ∧
    ∀ z : Plane, s z ∈ K → 3 * s z / 4 + η ≤ f z
  keep h e := by
    obtain ⟨f,cert,v⟩ := h
    have c := e.tag cert
    rw [Signal.rename_rename] at c
    exact ⟨f,c,v⟩

section
variable {s : Plane → ℝ} {K H : Set ℝ} {η ν : ℝ}

theorem Can.restrict (h : Can T (above x p a s K η)) (sub : H ⊆ K) :
    Can T (above x p a s H η) := by
  apply h.map
  rintro Y U i ⟨f,c,q⟩
  exact ⟨f,c,fun z hz => q z (sub hz)⟩

theorem Can.merge (h : Can T (above x p a s K η)) (k : Can T (above x p a s H η)) :
    Can T (above x p a s (K ∪ H) η) := by
  apply (h.both k).map
  rintro Y U i ⟨⟨f,c,q⟩,⟨g,d,w⟩⟩
  refine ⟨_,c.sup d,?_⟩
  rintro z (hz|hz)
  · exact le_max_of_le_left (q z hz)
  · exact le_max_of_le_right (w z hz)

theorem Can.raise {t e : ℝ}
    (h : Can T (checkAt x p a (3*t/4+e) {z | |s z - t| ≤ e})) :
    Can T (above x p a s (Icc t (t+e)) (e/4)) := by
  apply h.map
  rintro Y U i ⟨f,c,q⟩
  refine ⟨f,c,?_⟩
  rintro z ⟨l,u⟩
  have hzt : |s z - t| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_trans _ (q z hzt)
  linarith

theorem Can.less (h : Can T (above x p a s K η)) (hle : ν ≤ η) :
    Can T (above x p a s K ν) := by
  apply h.map
  rintro Y U i ⟨f,c,q⟩
  exact ⟨f,c,fun z hz => le_trans (add_le_add le_rfl hle) (q z hz)⟩

theorem Can.grid {l r e : ℝ} (hr : l ≤ r) (he : 0 < e)
    (grid : ∀ t ∈ Icc l r, Can T (checkAt x p a (3*t/4+e) {z | |s z - t| ≤ e})) :
    Can T (above x p a s (Icc l r) (e/4)) := by
  have step (n : ℕ) : Can T (above x p a s (Icc l (min r (l+n*e))) (e/4)) := by
    induction n with
    | zero =>
      apply (Can.raise (grid l ⟨le_rfl,hr⟩)).restrict
      rintro t ⟨ht,h'⟩
      exact ⟨ht, (le_min_iff.mp h').2.trans (by simp [he.le])⟩
    | succ n ih =>
      let t := min r (l+n*e)
      have ht : t ∈ Icc l r :=
        ⟨le_min hr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he.le)),
          min_le_left _ _⟩
      apply (ih.merge (Can.raise (grid t ht))).restrict
      rintro u ⟨hu,hr'⟩
      rcases le_total u t with left | right
      · exact Or.inl ⟨hu,left⟩
      · refine Or.inr ⟨right,?_⟩
        obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr'
        rw [Nat.cast_succ] at h₂
        unfold t
        rcases le_total r (l+n*e) with le | le
        · rw [min_eq_left le]; linarith
        · rw [min_eq_right le]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l) / e)
  have hh := (div_lt_iff₀ he).mp hn
  apply (step n).restrict
  rintro t ⟨h₁,h₂⟩
  exact ⟨h₁,le_min h₂ (by linarith)⟩

end

variable {s : Plane →ₗ[ℝ] ℝ}

theorem Bound.interval (h : Bound T p a x A) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (ok : clearOf A (Icc l r) s) : ∃ η : ℝ, 0 < η ∧ Can T (above x p a s (Icc l r) η) := by
  obtain ⟨e,he,grid⟩ := h.strip (intervals l r) (fun _ h' => hl.trans_le h'.1) ok
  exact ⟨e/4,by linarith,Can.grid hr he grid⟩

theorem Bound.program (h : Bound T p a x A) {l r ε : ℝ} (hl : 0 < l)
    (hr : l ≤ r) (ok : clearOf A (Icc l r) s) (he : 0 < ε) :
    ∃ (Y : Type) (V : Bose R L Y) (j : X → Y) (f : PL) (η : ℝ),
      T.Path V j ε ∧ V.Tag p a (Signal.rename j x) f ∧ 0 < η ∧
      ∀ z : Plane, s z ∈ Icc l r → 3 * s z / 4 + η ≤ f z := by
  obtain ⟨η,pos,mk⟩ := h.interval hl hr ok
  obtain ⟨Y,V,j,path,f,c,q⟩ := mk.run he
  exact ⟨_,_,_,_,_,path,c,pos,q⟩


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
