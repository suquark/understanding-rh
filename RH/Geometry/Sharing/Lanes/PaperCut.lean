module
public import RH.Geometry.Approximation.Match

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pair
open Motzkin

/-- Two finite cuts suffice. Downward convex sets need no closedness hypothesis. -/
theorem cut_mem_of_rows {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    {p : Pair} {s : Finset Pair} (hs : s.Nonempty) (h : ∀ q ∈ s, q ∈ A)
    (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  let F := ({p} : Finset Pair) ×ˢ s
  let L := bLinear.comp (LinearMap.snd ℝ Pair Pair)
  let B := ({p} : Set Pair) ×ˢ A
  have hB : Convex ℝ B := (convex_singleton _).prod hA
  have hF : ∀ z ∈ F, z ∈ B := by
    intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hz
    exact ⟨Finset.mem_singleton.mp hl,h _ hr⟩
  by_contra hn
  have small : ∀ z ∈ zeroes F difference, L z < p.b := by
    intro z hz
    obtain ⟨⟨(he : z.1 = p),hm⟩,hd⟩ := zeroes_keep hB hF difference z hz
    have hs : z.2.site = p.site := (sub_eq_zero.mp
      (show z.2.site - z.1.site = 0 from hd)).trans (congrArg Pair.site he)
    by_contra! hle
    apply hn
    exact down p.site z.2.b p.b hle (hs ▸ hm : Pair.mk p.site z.2.b ∈ A)
  obtain ⟨r,hr,hL⟩ : ∃ r, r < p.b ∧ ∀ z ∈ zeroes F difference, L z ≤ r := by
    by_cases h0 : (zeroes F difference).Nonempty
    · exact ⟨_, (Finset.sup'_lt_iff h0).mpr small,fun _ hz => Finset.le_sup' L hz⟩
    · exact ⟨p.b-1, by linarith,fun z hz => (h0 ⟨z,hz⟩).elim⟩
  let X := back F difference L r
  have ht := hp X
  rw [PL.sup'_apply,Finset.le_sup'_iff hs] at ht
  obtain ⟨q,hq,he⟩ := ht
  have hb : q.b + ⟪q.site - p.site,X⟫ ≤ r :=
    back_spec F difference L r hL (p,q) (Finset.mem_product.mpr ⟨by simp,hq⟩)
  rw [inner_sub_left] at hb
  change p X ≤ q X at he
  rw [apply_def,apply_def] at he
  linarith only [he,hb,hr]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pair
end
