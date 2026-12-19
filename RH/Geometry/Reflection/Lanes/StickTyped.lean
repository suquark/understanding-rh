import RH.Geometry.Reflection.Lanes.StickSum
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope TensorRate Reflection.Mirror
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace LocalMirror.IceLane
open Twist
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (J : Ice G K)

lemma stick_product {R : Type} (s : Finset R) (f : R → Obj K Plane) :
    ∀ᶠ u in G, J.score u (∏ i∈s, f i) ≤ ∑ i∈s, J.score u (f i) := by
  induction s using Finset.induction with
  | empty => simpa using (score_unit J).mono fun _ h => h.le
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    filter_upwards [ih, score_mul_le J (f i) (∏ j∈s, f j)] with _ a b
    exact b.trans (add_le_add le_rfl a)

lemma typed {s : Finset Plane} {X L : Type} [Finite X] [Fintype L] [Nonempty L]
    (hs : s.Nonempty) (P : Layout Plane X) (sub : P.supp ⊆ s) (t : L → X → K)
    {w : ℝ} (pos : 0 ≤ w) (le : w ≤ Flat.width s) (len : L → ℝ) (nn : ∀ j, 0 ≤ len j)
    (kraft : ∑ j, (2:ℝ)^(-len j) ≤ 1) (B : Ω → ℝ)
    (each : ∀ j, ∀ᶠ u in G, J.score u (Raw.of P (t j)).obj + w*len j ≤ B u)
    (n : ℕ) (hn : 0 < n) :
    ∀ᶠ u in G, n * J.score u (Raw.of P (∑ j,t j)).obj ≤
      n * (B u + (Flat.width s-w)*bits L) + (3*Flat.width s)*bits (L → Fin (n+1)) := by
  let U (f : Fin n → L) := tpi (fun i => t (f i))
  let V (a : L → Fin (n+1)) := ∑ f : {f // wordType f = a}, U f
  have expand : (Raw.of (P.pow n) (∑ a, V a)).obj = (Raw.of P (∑ j, t j)).obj ^ n := by
    rw [← Raw.power_obj]
    suffices (∑ a, V a) = tpi (fun _ : Fin n => ∑ j, t j) by rw [this]
    funext x
    simp only [V,Finset.sum_apply]
    change _ = ∏ i, (∑ j, t j) (x i)
    simp only [Finset.sum_apply]
    exact (Fintype.sum_fiberwise wordType (fun f => U f x)).trans
      (Fintype.prod_sum (fun i j => t j (x i))).symm
  have cover := (P.supp_pow n).trans sub
  let C (u : Ω) := n * (B u + (Flat.width s-w)*bits L) + Flat.width s
  have go (a : L → Fin (n+1)) : ∀ᶠ u in G, J.score u (Raw.of (P.pow n) (V a)).obj ≤ C u := by
    rcases isEmpty_or_nonempty {f // wordType f = a} with none|some
    · have hz : (Raw.of (P.pow n) (V a)).obj = 0 := Raw.obj_zero.mpr (by simp [V])
      let j : L := Classical.ofNonempty
      filter_upwards [J.score_nn (Raw.of P (t j)).obj,each j] with _ r b
      rw [hz,J.score_zero]
      have hb := (add_nonneg r (mul_nonneg pos (nn j))).trans b
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg hb (mul_nonneg (sub_nonneg.mpr le) (bits_nonneg _)))) (pos.trans le)
    have cap (i : {f // wordType f = a}) : ∀ᶠ u in G,
        J.score u (Raw.of (P.pow n) (U i.val)).obj ≤ n * B u - w * bits {f // wordType f = a} := by
      obtain ⟨f,rfl⟩ := i
      have eq : (Raw.of (P.pow n) (U f)).obj = ∏ i, (Raw.of P (t (f i))).obj :=
        Raw.pi_obj (fun i => Raw.of P (t (f i)))
      filter_upwards [stick_product J Finset.univ (fun i => (Raw.of P (t (f i))).obj),
        eventually_all.mpr each] with u mul unit
      have cost : J.score u (Raw.of (P.pow n) (U f)).obj + w * (∑ i, len (f i)) ≤ n*B u := by
        rw [eq,Finset.mul_sum]
        apply (add_le_add_left mul _).trans
        rw [← Finset.sum_add_distrib]
        simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => unit (f i))
      linarith only [cost,mul_le_mul_of_nonneg_left (bits_wordType_fiber f len kraft) pos]
    filter_upwards [capped J hs (P.pow n) cover (fun i : {f // wordType f = a} => U i.val)
      (fun u => n * B u - w * bits {f // wordType f = a}) cap] with u group
    obtain ⟨⟨f,rfl⟩⟩ := some
    have count := bits_wordType_fiber f (fun _ => bits L) (by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at count
    unfold C V
    linarith only [group, mul_le_mul_of_nonneg_left count (sub_nonneg.mpr le)]
  have hbits : 1 ≤ bits (L → Fin (n+1)) := by
    have count : 2 ≤ Fintype.card (L → Fin (n+1)) := by
      rw [Fintype.card_fun,Fintype.card_fin]
      exact le_trans (show 2 ≤ n+1 by omega) (Nat.le_self_pow Fintype.card_ne_zero _)
    rw [bits_eq,Real.logb,le_div_iff₀ Ice.logTwo,one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast count)
  filter_upwards [capped J hs (P.pow n) cover V C go,
    score_power J (Raw.of P (∑ j,t j)).obj n] with u h pow
  rw [expand,pow] at h
  unfold C at h
  linarith only [h,mul_le_mul_of_nonneg_left hbits (pos.trans le)]

end LocalMirror.IceLane
end
