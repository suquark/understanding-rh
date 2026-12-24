-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
import RH.Geometry.Reflection.Lanes.IceTag
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {S : Finset Plane} [Nonempty ↥S] {I N M : Type} [Fintype N] [Fintype M]
  [Finite I] [Nonempty I] (pr : I → Perm N)

lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    ∀ᶠ a in G, cost J a pr (x * Obj.map f y) = cost J a pr x + Fintype.card N * J.score a y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist pr (U.prod (V.map f)) = twist pr U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 pr U V
    · exact twist_factor2 pr U V
  filter_upwards [cost_eq J pr h,cost_eq J pr hx,
    J.score_mul (twist_ne pr hx) (pow_ne_zero (Fintype.card N) hy),
    J.score_pow hy (Fintype.card N)] with a x₁ x₂ y₁ y₂
  rw [← Raw.map_obj, ← Raw.prod_obj, x₁, eq, y₁, y₂, x₂]
  ring

lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    ∀ᶠ a in G, cost J a (full N) x = cost J a (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx]
  filter_upwards [cost_eq J (full N) hx,cost_eq J (full M) hx] with a x y
  rw [x,y, twist_congr U e, bits_congr e.permCongr]

lemma cost_pair (x y : Obj K (Pages S)) :
    ∀ᶠ a in G, cost J a pr (x * y) ≤ cost J a pr x + cost J a (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa using cost_nonneg J (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa using cost_nonneg J pr x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, C, _, c, ht⟩ := twist_pair pr U V
  let := Fintype.ofFinite C
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have tag := lower_tag J (ctr S) c L t (twist_ne pr hn) ht
  have same : Finset.univ.image (ctr S) = S := by ext; simp [ctr]
  rw [same,←htag] at tag
  filter_upwards [tag,score_mul_le J (twist pr U) (twist (full N) V),
    cost_eq J pr hn,cost_eq J pr hx,cost_eq J (full N) hy] with a h k xy x y
  rw [←Raw.prod_obj,xy,x,y]
  linarith only [h,k]

end LocalMirror.IceLane
end
