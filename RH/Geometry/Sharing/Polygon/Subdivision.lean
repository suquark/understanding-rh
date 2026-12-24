module
public import RH.Geometry.Sharing.Polygon.Frame
import Mathlib.Tactic.Linarith

/-! Only crossings of affine functions can change which old vertex
supports the moving segment. Choose each cut before assigning prices. -/
@[expose] public noncomputable section
namespace PlanarPrice
open OAI.NumberTheory.Transcendence Tensor Flat
open scoped RealInnerProductSpace Classical
variable {s : Finset Plane}

namespace Frame
variable (k : Frame s)

private lemma between {A B t u v : ℝ} (ht : t < v) (hu : v < u)
    (h : A ≤ B*v) (hn : A/B ∉ Set.Ioo t u) :
    A ≤ B*t ∧ A ≤ B*u := by
  rcases lt_trichotomy 0 B with b|b|b
  · refine ⟨?_,h.trans (mul_le_mul_of_nonneg_left hu.le b.le)⟩
    by_contra! q
    exact hn ⟨(lt_div_iff₀ b).mpr (by linarith),
      (div_lt_iff₀ b).mpr (by linarith only [h,mul_lt_mul_of_pos_left hu b])⟩
  · subst B; simp_all
  · refine ⟨h.trans (mul_le_mul_of_nonpos_left ht.le b.le),?_⟩
    by_contra! q
    exact hn ⟨(lt_div_iff_of_neg b).mpr (by linarith only [h,mul_lt_mul_of_neg_left ht b]),
      (div_lt_iff_of_neg b).mpr (by linarith)⟩

theorem chain {t u : ℝ} (ht : k.start ≤ t) (hu : t ≤ u) :
    Chain (k.stage t) (k.stage u) := by
  let cross (p : Plane × Plane) :=
    (k.h p.1 * k.y p.2 - k.h p.2 * k.y p.1) / (k.y p.2 - k.y p.1)
  suffices ∀ (F : Finset ℝ) (t u : ℝ), k.start ≤ t → t ≤ u →
      (∀ c ∈ s, ∀ b ∈ s, cross (c,b) ∈ Set.Ioo t u → cross (c,b) ∈ F) →
      Chain (k.stage t) (k.stage u) from
    this ((s ×ˢ s).image cross) t u ht hu (fun c hc b hb _ =>
      Finset.mem_image_of_mem cross (Finset.mem_product.mpr ⟨hc,hb⟩))
  intro F
  induction F using Finset.strongInductionOn
  · rename_i F ih
    intro a b ha hab sub
    rcases hab.eq_or_lt with rfl | hab
    · exact .refl _
    by_cases cut : ∃ x ∈ F, x ∈ Set.Ioo a b
    · obtain ⟨x,hx,ax,xb⟩ := cut
      have part := ih _ (Finset.erase_ssubset hx)
      refine .trans (part a x ha ax.le ?_) (part x b (ha.trans ax.le) xb.le ?_)
      · intro c hc d hd h
        exact Finset.mem_erase.mpr ⟨h.2.ne,sub c hc d hd ⟨h.1,h.2.trans xb⟩⟩
      · intro c hc d hd h
        exact Finset.mem_erase.mpr ⟨h.1.ne',sub c hc d hd ⟨ax.trans h.1,h.2⟩⟩
    obtain ⟨d,hd,hw⟩ := k.cover ((a+b)/2)
    have ends (c) (hc : c ∈ s) (hp : 0 < k.y c) :
        0 < k.y d ∧ k.slope c a ≤ k.slope d a ∧ k.slope c b ≤ k.slope d b := by
      obtain ⟨hp',win⟩ := hw c hc hp
      have cmp (z : ℝ) : k.slope c z ≤ k.slope d z ↔
          k.h c * k.y d - k.h d * k.y c ≤ (k.y d - k.y c)*z := by
        rw [slope,slope,div_le_div_iff₀ hp hp']
        constructor <;> intro h <;> linarith only [h]
      have notin : cross (c,d) ∉ Set.Ioo a b := fun h => cut ⟨_,sub c hc d hd h,h⟩
      rw [cmp,cmp]
      exact ⟨hp',between (by linarith) (by linarith) ((cmp _).mp win) notin⟩
    exact .one (k.step ha hab hd
      (fun c hc hp => ⟨(ends c hc hp).1,(ends c hc hp).2.1⟩)
      (fun c hc hp => ⟨(ends c hc hp).1,(ends c hc hp).2.2⟩))

end Frame

theorem outside (hs : s.Nonempty) {z : Plane} (hz : z ∉ convexHull ℝ (s : Set Plane)) :
    Chain s (insert z s) := by
  obtain ⟨w,h⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.FinitePlane.separate hz
  obtain ⟨k,lt,fin⟩ := frame (z:=z) (w:=w) hs (fun x hx => h x (subset_convexHull ℝ _ hx))
  simpa only [Frame.stage,Finset.insert_eq_of_mem k.contact,fin] using k.chain le_rfl lt.le

end PlanarPrice
end
