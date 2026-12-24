-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Wires.FireBranch
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]
attribute [local implicit_reducible] addTap addTaps
variable (T : Bose R L X) (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) (hj₀ : ∀ x, v₀ (j₀ x) ≤ 1) (t : ℝ)
private lemma coeff_times_C (d : X →₀ ℕ) (f : MvPolynomial X K) (a : K) :
    MvPolynomial.lcoeff K d (f * MvPolynomial.C a) = MvPolynomial.lcoeff K d f * a := by
  rw [MvPolynomial.lcoeff_apply,mul_comm,MvPolynomial.coeff_C_mul,mul_comm]
  rfl

private def hot_payload (l : L) (d : Deg X T.I) : MvPolynomial X K :=
  Signal.atLabel j₀ l (T.powers d.2)

private lemma hot_entry_eq (l : L) (d : Deg X T.I) :
    T.plain j₀ l d = MvPolynomial.lcoeff K d.1 (T.hot_payload j₀ l d) := rfl

section
variable (a : Pair) (z : Signal R L X)

private lemma hot_payload_addTap (l : L) (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).hot_payload j₀ l d =
      T.hot_payload j₀ l (splitTap d).1 * Signal.atLabel j₀ l z ^ (splitTap d).2 := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  simp only [AddEquiv.apply_symm_apply, hot_payload]
  rw [splitTap_symm]
  simp only [powers_addTap, map_mul, map_pow]

end
variable [Finite L] [Finite X]
include hnv hj₀

/-! ## Held values -/

lemma fire_addTap_C (a : Pair) {z : L → R} (hz : T.label.center.Has a.site z)
    (ha : a.b = 0 ∨ z = 0) :
    (T.addTap a (Signal.C z)).fire P j₀ t ≤ T.fire P j₀ t := by
  refine fire_le_pull P j₀ hnv hj₀ t _ _ (fun e => (splitTap e).1)
    (fun l e => z l ^ (splitTap e).2) le_rfl ?_ ?_ ?_ ?_
  · intro s _ _ h
    exact ((T.seat_addTap _ _).mp h).1
  · apply View.Has.pure (s := a.site)
    intro x y h
    exact congrArg₂ (fun (r : R) (n : ℕ) => r ^ n)
      (hz h.1) (((T.seat_addTap _ _).mp h.2).2 rfl)
  · intro l e
    rw [hot_entry_eq, hot_payload_addTap, Signal.atLabel_C, ← map_pow, coeff_times_C,
      hot_entry_eq, map_pow j₀]
    rfl
  · intro l e h
    rw [score_split]
    rcases ha with ha | rfl
    · simp [ha]
    · by_cases hn : (splitTap e).2 = 0
      · rw [hn]; simp
      · rw [Pi.zero_apply, zero_pow hn, map_zero, mul_zero] at h
        exact (h rfl).elim

/-! ## Row variables -/

lemma fire_addTap_row (x : X) :
    (T.addTap (T.row x) (Signal.var x)).fire P j₀ t ≤ T.fire P j₀ t := by
  classical
  -- Request the row degree less the tapped power; if negative, output zero.
  refine fire_le_pull P j₀ hnv hj₀ t _ _
    (fun e => (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2))
    (fun _ e => if (splitTap e).2 ≤ e.1 x then 1 else 0) le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    obtain ⟨⟨hr, ht⟩, hp⟩ := (T.seat_addTap _ _).mp h
    refine ⟨?_, ht⟩
    intro y hy
    have he : d.1 y = e.1 y := hr y hy
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, he]
    split
    · subst y
      rw [hp hy]
    · rfl
  · apply View.Has.pure (s := (T.row x).site)
    intro d e h
    exact congrArg₂ (fun n m : ℕ => if n ≤ m then 1 else (0 : R))
      (((T.seat_addTap _ _).mp h.2).2 rfl) (h.2.1 x rfl)
  · intro l e
    rw [hot_entry_eq, hot_payload_addTap, Signal.atLabel_var, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.lcoeff_apply, MvPolynomial.coeff_mul_monomial']
    simp only [Finsupp.single_le_iff]
    split
    · rw [map_one]
      rfl
    · rw [map_zero, mul_zero]
  · intro l e h
    split at h
    next hn =>
      have he : (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2) +
          ((Finsupp.single x (splitTap e).2, 0) : Deg X T.I) = (splitTap e).1 :=
        Prod.ext (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)) (add_zero _)
      rw [score_split, ← congrArg (T.score t) he, map_add, score_row_single,
        neg_add_cancel_right]
    · rw [map_zero, mul_zero] at h
      exact (h rfl).elim

/-! ## Products -/

variable (x y : Signal R L X)

lemma fire_addTap_mul (s : Plane) (a b : ℝ) :
    (T.addTap ⟨s, a + b⟩ (x * y)).fire P j₀ t ≤
      ((T.addTap ⟨s, a⟩ x).addTap ⟨s, b⟩ y).fire P j₀ t := by
  refine fire_le_copy P j₀ hnv hj₀ t _ _
    (fun e => splitTap.symm (splitTap.symm ((splitTap e).1, (splitTap e).2), (splitTap e).2))
    le_rfl ?_ ?_ ?_
  · intro r d e h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hn⟩, hn⟩
  · intro l e
    simp only [hot_entry_eq, hot_payload_addTap, map_mul, AddEquiv.apply_symm_apply, mul_pow, mul_assoc]
    rfl
  · intro l e _
    rw [score_split, score_addTap, score_addTap]
    simp only [mul_add, add_div, add_assoc, le_refl]

/-! ## Sums -/

lemma fire_addTap_add (a : Pair) :
    (T.addTap a (x + y)).fire P j₀ t ≤ ((T.addTap a x).addTap a y).fire P j₀ t := by
  -- Branch on the exponent chosen for x, using a binomial multiplier.
  have hk {n j : ℕ} {c : K} (h : c * j₀ (n.choose j) ≠ 0) : j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hj
    exact h (by simp [Nat.choose_eq_zero_of_lt hj])
  refine fire_le_branch P j₀ hnv hj₀ t _ _
    (fun e j => splitTap.symm (splitTap.symm ((splitTap e).1, j), (splitTap e).2 - j))
    (fun d => (splitTap (splitTap d).1).2)
    (fun _ e j => (splitTap e).2.choose j)
    le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro e j
    simp only [AddEquiv.apply_symm_apply]
  · intro s p q h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h.2
    have hx := ((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.1).1).2
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hx⟩, fun e => congrArg₂ _ (hn e) (hx e)⟩
  · apply View.Has.pure (s := a.site)
    intro p q h
    exact congrArg₂ (fun n j : ℕ => (n.choose j : R))
      (((T.seat_addTap _ _).mp h.2.2).2 rfl)
      (((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.2.1).1).2 rfl)
  · intro l e
    exact (Finset.finite_toSet _).subset fun _ h => hk h
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (fun _ h => hk h)]
    rw [hot_entry_eq, hot_payload_addTap, map_add, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hot_entry_eq, hot_payload_addTap, AddEquiv.apply_symm_apply, map_natCast, ← mul_assoc]
    rw [← map_natCast (MvPolynomial.C (σ := X) (R := K)), coeff_times_C]
    rfl
  · intro l e j h
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk h))
    rw [score_split, score_addTap, score_addTap, Nat.cast_sub hj, add_assoc, ← add_div,
      ← add_mul, add_sub_cancel]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end
