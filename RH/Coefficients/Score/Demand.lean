module
public import RH.Coefficients.Score.Pay
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
variable {Ω : Type*} {G : Filter Ω} {R K L X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

open Score

namespace Comparison
variable {J : Comparison G D t L} {U : J.Space X} {V : J.Space Y}
    {e : X → Y} {η : Signal R L X} {q : Bool} {n : ℕ} {f g : PL} {δ : ℝ}

structure Demand (J : Comparison G D t L) (U : J.Space X) (q : Bool) (n : ℕ) (f : PL)
    (η : Signal R L X) (δ : ℝ) : Prop where
  vanish : η.Vanishes
  pos : 0 < δ
  ok : payable D J.P t U.ρ (D.balance n q) η
  site : ∃ g : PL, (∀ r, (U.atScale r).Tapped η (g + PL.const (r * D.balance n q))) ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)

namespace Demand
theorem mono (h : J.Demand U q n f η δ) (hl : f ≤ g) : J.Demand U q n g η δ := by
  obtain ⟨k,hk,hgap⟩ := h.site
  exact ⟨h.vanish,h.pos,h.ok,k,hk, fun i => (hgap i).trans (add_le_add_left (hl _) _)⟩

theorem rename [Finite X] (h : J.Demand U q n f η δ) (he : U.Into V e) :
    J.Demand V q n f (Signal.rename e η) δ := by
  obtain ⟨k,hk,hgap⟩ := h.site
  exact ⟨h.vanish.rename _,h.pos,he.pay J.scalar.ultra h.ok,k,
    fun r => (he.go r).tapped (hk r),hgap⟩

theorem smul (h : J.Demand U q n f η δ) (a : R) : J.Demand U q n f (a • η) δ := by
  obtain ⟨k,hk,hgap⟩ := h.site
  exact ⟨h.vanish.smul _,h.pos,h.ok.smul J.scalar a,k,fun r => (hk r).smul _,hgap⟩

lemma of_pair {a : Pair} (h : J.Demand U q n a.pl η δ) (r : ℝ) :
    (U.atScale r).Taps η ⟨a.site,n * D.beta + δ - a.b + r * D.balance n q⟩ := by
  obtain ⟨_,ht,gap⟩ := h.site
  refine (ht r).2 _ fun P => ?_
  specialize gap (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at gap
  rw [Pair.pl_apply, Pair.mk_apply, PL.add_apply, PL.const_apply]
  linarith

lemma of_const {c : ℝ} (h : J.Demand U q n (.const c) η δ) (r : ℝ) :
    (U.atScale r).Taps η ⟨0,n * D.beta + δ - c + r * D.balance n q⟩ := by
  obtain ⟨_,ht,gap⟩ := h.site
  refine (ht r).2 _ fun P => ?_
  specialize gap (-P)
  simp at gap ⊢
  linarith

lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (hw : payable D J.P t U.ρ (D.balance n q) η)
    (ht : ∀ r, (U.atScale r).Taps η ⟨0,d + r * D.balance n q⟩)
    (hδ : 0 < δ) (h : n * D.beta + δ ≤ c + d) : J.Demand U q n (.const c) η δ := by
  refine ⟨h0,hδ,hw,.const d,fun r => ?_,by simpa using h⟩
  have e : PL.const d + PL.const (r * D.balance n q) =
      Pair.pl ⟨0,d + r * D.balance n q⟩ := by ext; simp
  rw [e]
  exact (ht r).tapped

lemma frob [hp : Fact p.Prime] (h : J.Demand U false 1 f η δ)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : J.Demand U true p g (η ^ p) (p*δ) := by
  obtain ⟨k,ht,hb⟩ := h.site
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h.vanish.pow hp.out.ne_zero,mul_pos hp' h.pos,?_,k.rescale (p:ℝ)⁻¹,?_,fun P => ?_⟩
  · rw [D.balance_frob]
    exact h.ok.pow J.scalar.ultra p
  · intro r
    have eq : k.rescale (p:ℝ)⁻¹ + PL.const (r*D.balance p true) =
        (k + PL.const (r*D.balance 1 false)).rescale (p:ℝ)⁻¹ := by
      ext
      simp only [PL.rescale_apply,PL.add_apply,PL.const_apply,div_inv_eq_mul,D.balance_frob,
        LocalData.balance_false]
      ring
    rw [eq]
    exact (ht r).pow hp.out.pos
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize hb ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at hb
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left hb hp'.le]

end Demand
end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
