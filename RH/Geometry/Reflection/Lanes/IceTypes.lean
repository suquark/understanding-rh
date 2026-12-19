import RH.Geometry.Reflection.Lanes.IceBlock
import RH.Geometry.Reflection.Lanes.LaneTest
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {S : Finset Plane} [Nonempty ↥S]

lemma score_power (x : Obj K Plane) (n : ℕ) :
    ∀ᶠ a in G, J.score a (x^n) = n * J.score a x := by
  rcases eq_or_ne x 0 with rfl|hx
  · cases n with
    | zero => simpa using score_unit J
    | succ n => simp [zero_pow]
  exact J.score_pow hx n

lemma one_list {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (pr : I → Perm N) (x : Obj K (Pages S)) :
    ∀ᶠ a in G, cost J a pr x ≤ Fintype.card N * perLane J a (Fintype.card N) x := by
  filter_upwards [cost_list_le J pr x, cost_congr J x (Fintype.equivFin N)] with u h e
  rw [perLane,mul_div_cancel₀ _ (by positivity : (Fintype.card N:ℝ) ≠ 0)]
  exact h.trans_eq e

section
open AffineRows
variable {X I : Type} [Finite I] [Finite X] [Nonempty X] (v : I → X → K)

lemma price_type (htip : tip ∉ S) {n : ℕ} (hn : 0 < n)
    (t : I → Fin (n+1)) [Nonempty (WordsOf t)]
    (D : X → X → K) (H : AddSubgroup (X → X → K)) [Fintype H]
    (cover : ∀ i, (fun x y => v i x * v i y) - D ∈ H) :
    ∀ᶠ a in G, 2 * (J.score a (cvType S v t) - Flat.width S * bits (WordsOf t)) ≤
      n * perLane J a (Fintype.card ↥H * n) (spanWire K S (X ⊕ X)).obj := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨pr,res⟩ := systems_coset htip v t D H cover
  have ne : (spanWire K S (X ⊕ X)).obj ≠ 0 := Raw.edge_ne _ _ _ _
  filter_upwards [one_list J pr (spanWire K S (X ⊕ X)).obj,
    cost_eq J pr ne,J.score_res res,score_power J (cvType S v t) (Fintype.card ↥H),
    score_power J ((cvType S v t)^(Fintype.card ↥H)) 2] with u hc e h x y
  rw [e, bits_prod, bits_fun, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] at hc
  rw [y,x,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card ↥H)
  linarith only [hc,h]

end

end LocalMirror.IceLane
end
