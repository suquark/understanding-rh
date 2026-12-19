module
public import RH.Coefficients.Score.Weighted
public import RH.Coefficients.Score.Atom
public import RH.Coefficients.Payments.SectorComparison
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score
open MvPowerSeries
variable {R K L X Y : Type} [CommRing R] [Field K]
variable {p : ℕ} {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}
variable {ρ : X → ℝ} {σ : Y → ℝ} {a b : ℝ} {x y : Signal R L X}
namespace payable

theorem zero : payable D P t ρ a (0 : Signal R L X) := by
  intro l d
  rw [map_zero,map_zero,map_zero]
  exact (Real.exp_pos _).le

theorem neg (hx : payable D P t ρ a x) : payable D P t ρ a (-x) := by
  intro l d
  rw [map_neg,map_neg,P.map_neg]
  exact hx l d

theorem sub (hv : IsNonarchimedean P) (hx : payable D P t ρ a x) (hy : payable D P t ρ a y) :
    payable D P t ρ a (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hv hy.neg

theorem sum {I : Type} {s : Finset I} {f : I → Signal R L X} (hv : IsNonarchimedean P)
    (h : ∀ i ∈ s, payable D P t ρ a (f i)) : payable D P t ρ a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add hv (ih h.2)

theorem var (i : X) (e : ρ i = a) :
    payable D P t ρ a (Signal.var i : Signal R L X) := by
  intro l
  rw [D.image_var,← e]
  exact Pays.variable_pay _

theorem rename [Finite X] (hv : IsNonarchimedean P) (hx : payable D P t ρ a x)
    {f : X → Y} (e : ∀ i, σ (f i) = ρ i) :
    payable D P t σ a (Signal.rename f x) := by
  intro l
  rw [D.image_rename]
  exact (hx l).rename hv fun i => by rw [e]

theorem smul (h : D.Scalar t P H) (hx : payable D P t ρ a x) (r : R) :
    payable D P t ρ a (r • x) := by
  intro l d
  have hs : D.image l (r • x) = D.φ r • D.image l x := by
    rw [LocalData.image_apply, LocalData.image_apply,Signal.map_apply,Signal.map_apply]
    simp [Algebra.smul_def]
    exact Or.inl rfl
  rw [hs,map_smul,smul_eq_mul,map_mul]
  exact (mul_le_of_le_one_left (P.nonneg _) (h.integral r)).trans (hx l d)

end payable
end OAI.NumberTheory.ExtendedRiemannHypothesis.Score
end
