module
public import RH.Coefficients.Score.PowerPayment
public import RH.Coefficients.Score.QGrid

/-! The row and power degrees of the new part are independent. Each
new pair contributes its degree difference, less the fixed loss. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open Graded Finset
open scoped Classical
variable {R K L X Y : Type} [CommRing R] [Field K] [CharZero K] [Fintype Y]
    {p : ℕ} [hp : Fact p.Prime] {D : LocalData R K p} {t : ℝ} {P H : AbsoluteValue K ℝ}

private lemma at_point (p n r : ℕ) (f x y : Signal R L X) (l : L) :
    PowerProjection.shifted p n r f x y l = PowerProjection.J p n r (f l) (x l,y l) := by
  change Pi.evalRingHom _ l (PowerProjection.shifted p n r f x y) = _
  by_cases hr : r ≤ n <;>
    simp [PowerProjection.J,PowerProjection.shifted,hr,PowerProjection.read,
      PowerProjection.factor,Finset.sum_apply,ite_apply]

omit [Fintype Y] in
private lemma products (hs : D.Scalar t P H) (ρ : X → ℝ) (x : Y → L → R) (U : Y → X)
    (d₀ d₁ : Y → Signal R L X)
    (hd₀ : ∀ i, payable D P t ρ 0 (d₀ i))
    (splits : ∀ i, d₀ i+d₁ i = Signal.C (x i))
    (hρ : ∀ i, ρ (U i) = D.beta) (hx : ∀ i l, (p:R) ∣ x i l ^ p - x i l)
    (n r : Y → ℕ) (s : Finset Y) :
    payable D P t ρ (∑ i ∈ s, ((n i:ℝ)-r i-((p:ℝ)-1))*D.beta)
      (∏ i ∈ s, PowerProjection.shifted p (n i) (r i) (Signal.C (x i) - Signal.var (U i)) (d₀ i) (d₁ i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    intro l
    rw [map_one,zero_div]
    exact Pays.one
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (PowerProjection.shifted_payable hs ρ (x i) (d₀ i) (d₁ i) (hd₀ i) (splits i) (U i) (hρ i) (hx i) _ _).mul hs.ultra ih

private lemma split_cost (σ : X → ℝ) (b t : ℝ) (u : X →₀ ℕ) (v : Y →₀ ℕ) :
    cost (fun i => Sum.elim σ (fun _ : Y => b) i / t) (u.sumElim v) =
      cost (fun i => σ i / t) u + ∑ i, (v i:ℝ)*(b/t) := by
  unfold cost
  rw [Finsupp.sum_sumElim]
  congr 1
  exact Finsupp.sum_fintype _ _ (by simp)

private lemma difference {I : Type} (ρ : X → ℝ) (γ : I → ℝ) (t b p : ℝ)
    (d : Deg (X ⊕ Y) (I ⊕ Y)) :
    cost (fun i => ρ i / t) (Graded.split d).1.1 -
      (cost (fun i => γ i / t) (Graded.split d).1.2 +
        (∑ i : Y, ((d.2 (.inr i):ℝ) - d.1 (.inr i) - (p-1))*b)/t) =
    debit (Sum.elim ρ (fun _ : Y => b)) (Sum.elim γ (fun _ : Y => b)) t d +
      (Nat.card Y:ℝ)*(p-1)*b/t := by
  obtain ⟨⟨u,v⟩,rfl⟩ := Graded.split.symm.surjective d
  rw [Graded.split.apply_symm_apply]
  change cost _ u.1 - (cost _ u.2 + (∑ i, ((v.2 i:ℝ)-v.1 i-(p-1))*b)/t) =
    debit _ _ _ (u.1.sumElim v.1,u.2.sumElim v.2) + _
  rw [debit]
  simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,split_cost,sub_mul,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  simp_rw [← mul_div_assoc,← sum_div]
  ring

theorem grid_paid (hs : D.Scalar t P H) (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ)
    (valid : ∀ i, payable D P t ρ (γ i) (T.tap i))
    (a r : Y → Pair) (x : Y → L → R) (U : Y → X)
    (d₀ d₁ : Y → Signal R L X)
    (hd₀ : ∀ i, payable D P t ρ 0 (d₀ i))
    (splits : ∀ i, d₀ i+d₁ i = Signal.C (x i))
    (hρ : ∀ i, ρ (U i) = D.beta) (hx : ∀ i l, (p:R) ∣ x i l ^ p - x i l)
    (l : L) (d : Deg (X ⊕ Y) (T.I ⊕ Y)) :
    P ((grid D.φ t T a r (fun i => Signal.C (x i) - Signal.var (U i)) p
      (fun i => (d₀ i,d₁ i))).coeff l d) ≤
    Real.exp (debit (Sum.elim ρ (fun _ : Y => D.beta))
      (Sum.elim γ (fun _ : Y => D.beta)) t d + (Nat.card Y:ℝ)*((p:ℝ)-1)*D.beta/t) := by
  have base := payable.powers hs.ultra valid (Graded.split d).1.2 l
  have extra := products hs ρ x U d₀ d₁ hd₀ splits hρ hx (fun i => d.2 (.inr i)) (fun i => d.1 (.inr i)) univ l
  have step := (base.mul hs.ultra extra) (Graded.split d).1.1
  rw [← map_mul,Signal.atLabel_apply,Signal.map_apply,MvPolynomial.lcoeff_apply,
    MvPolynomial.coeff_map,difference] at step
  simp only [Pi.mul_apply,prod_apply,at_point] at step
  exact step

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
