module
public import RH.Prices.Requests.Quotation
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace Certified.Kit.LocalSheet
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : I → I → ℝ}

namespace Quotation
variable (r : Quotation G v rate)
variable {A Y R : Type} [Finite Y] [Finite R]

variable [Fintype A] {T : A × Y → K} {U : (A × Y) × (R × R) → K}
lemma diagram (L : Layout I Y) (x z : I) (hn : T ≠ 0) (nu : U ≠ 0)
    {D : Type} [Fintype D] [Nonempty D] {f g : A → R → D → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    ∀ᶠ w in G, r.money (((atom x A).prod L).prod (Layout.wire x z R)) U w ≤
      r.money ((atom z A).prod L) T w + rate x z * log (Nat.card D) + r.σ := by
  have ht := r.via_table (N := (atom z A).prod (Layout.wire x z D))
    (L := ((atom z A).prod L).prod (Layout.wire x z D))
    (M := ((atom x A).prod L).prod (Layout.wire x z R)) (tmul_wire_ne D hn) nu
    (f := fun q => ((q.2.1,q.1.1.2),q.2.2))
    (g := fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) (by
        intro q q' e; dsimp only
        rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]))
      (Layout.At.pure (s := z) (by
        intro q q' e; dsimp only
        rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl])))
    (by
      intro q
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..))
    (by
      rintro ⟨⟨i,y⟩,s,t⟩
      simp [h, Fintype.sum_prod_type,wire,Finset.mul_sum])
  filter_upwards [ht,r.product ((atom z A).prod L) (Layout.wire x z D) hn (wire_ne K D),
    r.wired x z D] with w u p q
  rw [p] at u
  linarith only [u,(abs_le.mp q).2]

lemma pull (L : Layout I Y) (hT : T ≠ 0) (hU : U ≠ 0)
    {a b x : I} {c t : ℝ}
    (hc : HasCut v T U (rate a b) c) (ht : t ≤ 1) (hx : Pose.Between (rate) a b x t) :
    ∀ᶠ w in G,
      let bill := r.money (((atom x A).prod L).prod (Layout.wire a b R)) U w
        - rate a b * log (Nat.card R) - 3*r.σ
      bill ≤ r.money ((atom x A).prod L) T w ∧
        bill ≤ r.money ((atom b A).prod L) T w + (1-t) * c := by
  obtain ⟨D,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : I) :
      ∀ᶠ w in G, r.money (((atom x A).prod L).prod (Layout.wire a b R)) U w ≤
        r.money ((atom z A).prod L) T w + rate x z * log (Nat.card D)
          + (rate a x + rate z b) * log (Nat.card R) + 3*r.σ := by
    filter_upwards [r.move_wire _ U hU a b x z,r.diagram L x z hT hU hf hg h] with w h₁ h₂
    linarith only [h₁,h₂]
  filter_upwards [key x,key b] with w u v
  dsimp only
  rw [r.self, hx.1, hx.2] at u
  rw [hx.1, hx.2, r.self] at v
  constructor
  · linarith only [u]
  · linarith only [v, mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]

end Quotation
end Certified.Kit.LocalSheet
end
