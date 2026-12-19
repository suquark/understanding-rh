module
public import RH.Geometry.Sharing.Lanes.PaperPanel
@[expose] public noncomputable section
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {α β γ : Type} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
namespace Panel

theorem mix_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1)
    (h : ∀ c ε, 0 < ε → ∃ (a : α) (b : β),
      ∀ᶠ u in G, C c u ≤ x * A a u + y * B b u + ε)
    {D : Panel G} (ha : showRows G A ≤ D) (hb : showRows G B ≤ D) :
    showRows G C ≤ D := by
  refine le_trans (b:=showRows G (Sum.elim A B)) ?_ ?_
  · rw [le_rows]
    intro c ε he
    obtain ⟨a,b,ok⟩ := h c ε he
    refine ⟨{Sum.inl a,Sum.inr b},?_⟩
    filter_upwards [ok] with u hu
    rcases le_total (A a u) (B b u) with h|h
    · refine ⟨.inr b,by simp,?_⟩
      simp only [Sum.elim_inr,add_zero]
      linarith only [hu,mul_le_mul_of_nonneg_left h hx,congrArg (· * B b u) hxy]
    refine ⟨.inl a,by simp,?_⟩
    simp only [Sum.elim_inl,add_zero]
    linarith only [hu,mul_le_mul_of_nonneg_left h hy,congrArg (· * A a u) hxy]
  apply (show ∀ D : Panel G, showRows G A ≤ D → showRows G B ≤ D →
    showRows G (Sum.elim A B) ≤ D from ?_) D ha hb
  refine ind ?_
  intro _ _ l r
  rw [le_rows] at l r ⊢
  rintro (a|b)
  · exact l a
  · exact r b

theorem mix_half (h : ∀ c ε, 0 < ε → ∃ (a : α) (b : β),
      ∀ᶠ u in G, C c u ≤ 1/2 * A a u + 1/2 * B b u + ε) :
    showRows G C + showRows G C ≤ showRows G A + showRows G B := by
  rw [←two_nsmul,nsmul_rows _ (by decide : 0 < (2:ℕ)),add_rows,le_rows]
  intro c ε he
  obtain ⟨a,b,ok⟩ := h c _ (half_pos he)
  refine ⟨{(a,b)},?_⟩
  filter_upwards [ok] with u hu
  refine ⟨(a,b),by simp,?_⟩
  norm_num only [Nat.cast_ofNat]
  linarith only [hu]

end Panel
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
