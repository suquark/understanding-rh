module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Coefficients.FiniteCuts.Products.Compose

/-! One finite program for the whole band. All points on its vertical
lines are tested, and the final certificate has a uniform positive gap. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
    {p a b : ℕ}

def above (x : Signal R L X) (p a : ℕ) (s : Plane → ℝ) (K : Set ℝ) : Goal R L X where
  holds V i := ∃ (f : PL), V.Tag p a (Signal.rename i x) f ∧
    ∀ z : Plane, s z ∈ K → 13*s z/16 ≤ f z
  keep h e := by
    obtain ⟨f,cert,v⟩ := h
    have c := e.tag cert
    rw [Signal.rename_rename] at c
    exact ⟨f,c,v⟩

section
variable {s : Plane → ℝ} {K H : Set ℝ}

theorem Can.restrict (h : Can T (above x p a s K)) (sub : H ⊆ K) :
    Can T (above x p a s H) := by
  apply h.map
  rintro Y U i ⟨f,c,q⟩
  exact ⟨f,c,fun z hz => q z (sub hz)⟩

theorem Can.merge (h : Can T (above x p a s K)) (k : Can T (above x p a s H)) :
    Can T (above x p a s (K ∪ H)) := by
  apply (h.both k).map
  rintro Y U i ⟨⟨f,c,q⟩,⟨g,d,w⟩⟩
  refine ⟨_,c.sup d,?_⟩
  rintro z (hz|hz)
  · exact le_max_of_le_left (q z hz)
  · exact le_max_of_le_right (w z hz)

/-- Use the left endpoint t of each subinterval, including its right endpoint. -/
theorem Can.grid {l r e : ℝ} (hr : l ≤ r) (he : 0 < e)
    (grid : ∀ t ∈ Icc l r, Can T (above x p a s (Icc t (t+e)))) :
    Can T (above x p a s (Icc l r)) := by
  have step (n : ℕ) : Can T (above x p a s (Icc l (min r (l+n*e)))) := by
    induction n with
    | zero =>
      apply (grid l ⟨le_rfl,hr⟩).restrict
      rintro t ⟨ht,h'⟩
      exact ⟨ht, (le_min_iff.mp h').2.trans (by simp [he.le])⟩
    | succ n ih =>
      let t := min r (l+n*e)
      have ht : t ∈ Icc l r :=
        ⟨le_min hr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he.le)),
          min_le_left _ _⟩
      apply (ih.merge (grid t ht)).restrict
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

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
