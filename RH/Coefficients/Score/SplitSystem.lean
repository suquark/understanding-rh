module
public import RH.Coefficients.Score.SplitPrice
public import RH.Coefficients.Score.QPay

/-! Keep both summands through the two local changes of indices.
After estimating the corrected entries, remove the auxiliary taps. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter Panel PriceDescent.Window
open scoped Classical
variable {R K L X Y : Type} [CommRing R] [Field K]
    {Ω : Type*} {G : Filter Ω} {P H : AbsoluteValue K ℝ}
    {p : ℕ} {D : LocalData R K p} {t : ℝ}

private lemma cold_facts (hs : D.Scalar t P H) :
    IsNonarchimedean H ∧ ∀ y, H (D.φ y) ≤ 1 := by
  have one (x : K) : H x ≤ 1 := by
    by_contra! h
    exact (Real.log_pos h).ne' (hs.cold_log _)
  have eq (x : K) (h : x ≠ 0) : H x = 1 := by
    rw [← Real.exp_log (H.pos h),hs.cold_log,Real.exp_zero]
  refine ⟨fun x y => ?_,fun y => one _⟩
  by_cases h : x = 0
  · rw [h,zero_add]
    exact le_max_right ..
  exact (one _).trans ((eq x h).ge.trans (le_max_left ..))

private lemma at_base (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ) :
    tilt T ρ γ 0 = T := by simp [tilt]

variable [Finite L] [Finite X] [Fintype Y] [CharZero K] [hp : Fact p.Prime]
attribute [local implicit_reducible] tilt supply Bose.addTaps

theorem system_price (hot : Family G P (id : Plane → Plane))
    (cold : Family G H (id : Plane → Plane)) (cover : hot.Covers cold 0)
    (hs : D.Scalar t P H) (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ)
    (valid : ∀ i, payable D P t ρ (γ i) (T.tap i))
    (a r : Y → Pair) (w : Y → L → R) (U : Y → X)
    (hρ : ∀ i, ρ (U i) = D.beta) (hw : ∀ i l, (p:R) ∣ w i l ^ p - w i l)
    (u v : Y → Pair) (x y : Y → Signal R L X)
    (hxy : ∀ i, x i+y i = Signal.C (w i))
    (hzx : ∀ i, payable D P t ρ 0 (x i)) (hzy : ∀ i, payable D P t ρ 0 (y i))
    (tx : ∀ d : ℝ, ∀ i, (tilt T ρ γ d).Taps (x i) (u i))
    (ty : ∀ d : ℝ, ∀ i, (tilt T ρ γ d).Taps (y i) (v i))
    (ha : ∀ i, u i = Pair.mk (a i).site ((p:ℝ)*((a i).b+D.beta)))
    (hr : ∀ i, v i = Pair.mk (r i).site ((p:ℝ)*((r i).b+D.beta))) :
    hot.bose D.φ t (system (tilt T ρ γ 1)
      (fun i => shift D.beta (a i)) (fun i => shift D.beta (r i))
      (fun i => Signal.C (w i)-Signal.var (U i))) ≤
    cold.bose D.φ t (system T a r (fun i => Signal.C (w i)-Signal.var (U i))) +
      value G ((Nat.card Y:ℝ)*((p:ℝ)-1)*D.beta/t) := by
  let z (i : Y) : Signal R L X := Signal.C (w i)-Signal.var (U i)
  have raised := supply_tilt_eq T u v x y hot hs.ultra D.φ hs.integral hs.pos
    (fun i => shift D.beta (a i)) (fun i => shift D.beta (r i)) z hp.out.pos
    ρ γ 1 (tx 1) (ty 1) (fun i => by rw [ha];exact ⟨rfl,le_rfl⟩)
    (fun i => by rw [hr];exact ⟨rfl,le_rfl⟩)
  obtain ⟨ultra,hint⟩ := cold_facts hs
  have limit (u a : Y → Pair)
      (e : ∀ i, u i = Pair.mk (a i).site ((p:ℝ)*((a i).b+D.beta))) (i : Y) :
      (a i).site = (u i).site ∧ p*(a i).b ≤ (u i).b := by
    rw [e]
    exact ⟨rfl,mul_le_mul_of_nonneg_left (le_add_of_nonneg_right D.beta_pos.le) (Nat.cast_nonneg _)⟩
  have plain := supply_eq cold ultra D.φ hint hs.pos T a r z hp.out.pos u v x y
    (by simpa only [at_base] using tx 0) (by simpa only [at_base] using ty 0)
    (limit u a ha) (limit v r hr)
  exact le_trans raised.ge ((grid_price hot cold cover hs (supply T u v x y) ρ (charge γ)
    (supply_valid T u v x y valid hzx hzy) a r w U x y hzx hxy hρ hw).trans_eq (congrArg (· + _) plain))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
