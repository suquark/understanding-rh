import RH.Geometry.Reflection.Lanes.IceBlock
import RH.Geometry.Reflection.Lanes.PairTest
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real Equiv
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist AffineRows
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

variable {S : Finset Plane} [Nonempty ↥S] {N : ℕ}

lemma per_res {x y : Obj K (Pages S)} (h : x.Res y) :
    ∀ᶠ a in G, perLane J a N y ≤ perLane J a N x := by
  filter_upwards [cost_res J (full (Fin N)) h] with u h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg N)

lemma per_mul (x y : Obj K (Pages S)) :
    ∀ᶠ a in G, perLane J a N (x*y) ≤ perLane J a N x + perLane J a N y := by
  filter_upwards [cost_pair J (full (Fin N)) x y] with u h
  unfold perLane
  rw [← add_div]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg N)

lemma per_unit :
    ∀ᶠ a in G, perLane J a N (1 : Obj K (Pages S)) = 0 := by
  filter_upwards [cost_one J (full (Fin N)) (S:=S)] with u h
  rw [perLane,h,zero_div]

lemma per_pow (x : Obj K (Pages S)) (n : ℕ) :
    ∀ᶠ a in G, perLane J a N (x^n) ≤ n * perLane J a N x := by
  induction n with
  | zero =>
    filter_upwards [per_unit J (S:=S) (N:=N)] with u h
    simp [h]
  | succ n ih =>
    filter_upwards [ih,per_mul J (N:=N) (x^n) x] with u h m
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact m.trans (add_le_add h le_rfl)

lemma per_factor (hN : 0 < N) {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    ∀ᶠ a in G, perLane J a N (x * Obj.map f y) = perLane J a N x + J.score a y := by
  filter_upwards [cost_factor J (full (Fin N)) hx hy hf] with u e
  rw [perLane,perLane,e,Fintype.card_fin,add_div,mul_div_cancel_left₀ _ (by positivity)]

lemma per_route (hN : 0 < N) :
    ∀ᶠ a in G, perLane J a N (route K S) = 2 := by
  let x := (Raw.edge K tip 0 (Fin 2)).obj
  let y := (Raw.edge K 0 tip (Fin 2)).obj
  have nx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have ny : y ≠ 0 := Raw.edge_ne _ _ _ _
  have n₁ : Obj.map (page1 S) x ≠ 0 := by simpa using nx
  filter_upwards [per_factor J hN n₁ ny (.inr rfl),per_factor J hN (S:=S) one_ne_zero nx (.inl rfl),
    per_unit J (S:=S) (N:=N),J.score_edge tip 0,J.score_edge 0 tip] with u b c z d e
  rw [one_mul,z,zero_add] at c
  change perLane J u N (Obj.map (page1 S) x * Obj.map (page2 S) y) = _
  rw [b,c]
  unfold x y
  rw [d,e,dist_comm]
  norm_num

end LocalMirror.IceLane
end
