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

lemma cost_blocks (x : Obj K (Pages S)) :
    ∀ᶠ a in G, cost J a (blocks N M) x = cost J a (full N) x + cost J a (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx]
  filter_upwards [cost_eq J (blocks N M) hx, cost_eq J (full N) hx,cost_eq J (full M) hx,
    J.score_mul (twist_ne (full N) hx) (twist_ne (full M) hx)] with a h x y p
  rw [h,x,y,twist_blocks,p,bits_prod]
  ring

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

lemma cost_list_le (x : Obj K (Pages S)) :
    ∀ᶠ a in G, cost J a pr x ≤ cost J a (full N) x := by
  filter_upwards [cost_pair J pr 1 x, cost_one J pr (S:=S)] with u h e
  simpa only [one_mul,e,zero_add] using h

lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    ∀ᶠ a in G, cost J a (full (Fin m)) x + cost J a (full (Fin n)) x ≤
      cost J a (full (Fin (m + n))) x := by
  filter_upwards [cost_blocks J x (N:=Fin m) (M:=Fin n),cost_congr J x (finSumFinEquiv (m:=m) (n:=n)),
    cost_list_le J (blocks (Fin m) (Fin n)) x] with u h e b
  rw [←h,←e]
  exact b

lemma at_multiple (x : Obj K (Pages S)) {k : ℕ} {L : ℝ}
    (hl : ∀ᶠ a in G, k * L < cost J a (full (Fin k)) x) (n : ℕ) (hn : 0 < n) (hd : k ∣ n) :
    ∀ᶠ a in G, L < perLane J a n x := by
  suffices h : ∀ᶠ a in G, (n:ℝ)*L < cost J a (full (Fin n)) x from
    h.mono fun _ h => (lt_div_iff₀' (by positivity : 0 < (n:ℝ))).mpr h
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hn
  clear hn
  induction j,hj using Nat.le_induction with
  | base => rw [Nat.mul_one]; exact hl
  | succ j _ ih =>
    filter_upwards [ih,hl,cost_add J x (k*j) k] with u ih hl h
    rw [Nat.mul_succ, Nat.cast_add, add_mul]
    exact (add_lt_add ih hl).trans_le h

end LocalMirror.IceLane
end
