import RH.Geometry.Reflection.Lanes.DirectSize

/-! Use one list of all orders of the same rows. Independent copies
of the matrix blocks accommodate any positive multiple of the period. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror
open PriceDescent.Window Filter Real LocalMirror.IceLane Twist Equiv
open UniformDigits.BinaryInitial
open scoped Classical
noncomputable section
namespace BinaryExplicit.DirectList
variable {Ω : Type*} {G : Filter Ω} (J : Ice G K) {E : ℝ}
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]

/-- The full and chosen permutation lists use the very same S. Take
the first tensor to be 1 in the relative-permutation comparison. -/
theorem one_list (Q : Plane) {D₀ : Type} [Finite D₀] [Nonempty D₀] {S : Finset Plane} [Nonempty ↥S] {N : Type} [Fintype N] [Nonempty N]
    (D : Type) [Finite D] [Nonempty D] (pr : D₀ → Perm N) :
    ∀ᶠ u in G, J.score u (twist pr (spanWire K S Q D)) - Flat.width S * bits D₀ ≤
      Fintype.card N * perLane J u (Fintype.card N) (spanWire K S Q D).obj := by
  let U := spanWire K S Q D
  have nu : U.obj ≠ 0 := Raw.edge_ne _ _ _ _
  filter_upwards [cost_pair J pr 1 U.obj,cost_one J (S:=S) pr,
    cost_eq J pr nu,cost_congr J U.obj (Fintype.equivFin N)] with u h z e c
  rw [one_mul,z,zero_add,e,c] at h
  rw [perLane,mul_div_cancel₀ _ (by positivity : (0:ℝ) < Fintype.card N).ne']
  exact h

theorem fixed_price (he : 0 < E) (v : I → X → K)
    (H : AddSubgroup (X → X → K)) [Fintype H] (P : Type) [Fintype P] [Nonempty P]
    (cover : ∀ i, (fun x y => v i x * v i y) ∈ H) :
    ∀ᶠ a in G, 2 * (J.score a (cv (E • tip) (controller E) (expand v (orders I))) -
        Flat.width (controller E) * bits (Perm I)) ≤
      Fintype.card I * perLane J a (Fintype.card (H × P) * Fintype.card I)
        (spanWire K (controller E) (E • tip) (X ⊕ X)).obj := by
  have : Nonempty ↥(controller E) := ⟨⟨0,(controlled he).origin⟩⟩
  let U := cv (E • tip) (controller E) (expand v (orders I))
  obtain ⟨pr,res⟩ := fixed_orders (above_controller he) v H P cover
  filter_upwards [one_list J (E • tip) (S:=controller E) (X ⊕ X) pr, J.score_res res,
    score_power J U (Fintype.card (H × P)),
    score_power J (U ^ Fintype.card (H × P)) 2] with u hc h x y
  rw [bits_prod,bits_fun,Nat.card_eq_fintype_card,
    Fintype.card_prod (α:=H × P),Nat.cast_mul] at hc
  change J.score u ((U ^ Fintype.card (H × P)) ^ 2) ≤ _ at h
  rw [y,x,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (H × P))
  unfold U at h
  linarith only [hc,h]

theorem short (he : 0 < E) (a : X)
    (H : AddSubgroup (X → X → K)) [Fintype H] (P : Type) [Fintype P] [Nonempty P]
    (cover : ∀ i, (fun x y => row a i x * row a i y) ∈ H) :
    ∀ᶠ u in G, 2 * (J.score u (cv (E • tip) (axis E) (Comm.v (X:=X))) -
        Flat.width (axis E) * bits (Comm.H X) - 3*E) ≤
      perLane J u (Fintype.card (H × P) * Nat.card (Face a))
        (spanWire K (controller E) (E • tip) (X ⊕ X)).obj := by
  rw [Nat.card_eq_fintype_card]
  have o : 0 ∈ axis E := by simp [axis]
  have sub : axis E ⊆ controller E := by
    intro x h
    simp only [axis,controller,Finset.mem_insert,Finset.mem_singleton] at h ⊢
    tauto
  obtain ⟨h₁,h₂⟩ := tip_width he o
  have gap := mul_le_mul_of_nonneg_left (order_bits a) (sub_nonneg.mpr h₁)
  have cap := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 3 * (Fintype.card (Face a):ℝ) by positivity)
  filter_upwards [face_price a J (E • tip) o sub, fixed_price J he (row a) H P cover] with u t p
  rw [bits_fun,Nat.card_eq_fintype_card] at t gap
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (Face a))
  linarith only [t,p,gap,cap,congrArg (· * bits (Perm (Face a))) (controller_extra he)]

end BinaryExplicit.DirectList
