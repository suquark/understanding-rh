module
public import RH.Coefficients.Score.SplitGrid
public import RH.Coefficients.Payments.SectorIntegral

/-! In N copies, the fixed scalar loss occurs N times. The rate divides
by N. The same degree totals and the same sector work at both prices. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Graded Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {P H : AbsoluteValue K ℝ}
    (hot : Family G P (id : Plane → Plane)) (cold : Family G H (id : Plane → Plane))
    (cover : hot.Covers cold 0)
    {L X I : Type} [Finite L] [Finite X] [Finite I]

include cover in
lemma graded_loss (a : Graded K L X I) (s w : Deg X I →+ ℝ) (loss : ℝ)
    (hi : ∀ l d, P (a.coeff l d) ≤ Real.exp (w d + loss))
    (hs : ∀ d, a.score d + w d = s d) :
    hot.graded a ≤ cold.graded {a with score := s} + value G loss := by
  apply Panel.toCosts.mpr
  rintro ⟨⟨n,d⟩,hn,hne⟩ ε he
  change 0 < n at hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨{⟨⟨n,d⟩,hn,hne⟩},?_⟩
  have live := (not_congr ((a.sectorView_separates n d).expand_eq_zero _)).mpr hne
  have bound (i) : P ((a.sectorView n d).expand (a.sector n d) i) ≤ Real.exp (w d + n*loss) := by
    by_cases e : i ∈ Set.range (a.sectorView n d).encode
    · obtain ⟨u,rfl⟩ := e
      rw [(a.sectorView_separates n d).expand_encode, Graded.sector, map_prod]
      have hw : (∑ i, w (u.2 i)) = w d := by rw [← map_sum,u.2.sum_eq]
      refine le_trans (Finset.prod_le_prod₀ (fun _ _ => P.nonneg _) (fun i _ => hi (u.1 i) (u.2 i))) ?_
      rw [← Real.exp_sum,Finset.sum_add_distrib,hw,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    rw [View.expand_of_notMem _ _ e, map_zero]
    exact (Real.exp_pos _).le
  filter_upwards [cover _ _ live (w d+n*loss) bound (mul_pos he hp)] with u hu
  refine ⟨_,Finset.mem_singleton_self _,?_⟩
  simp only [Family.grade]
  rw [div_le_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne']
  change hot.real _ _ u + a.score d ≤ cold.real (a.sectorView n d).layout
    ((a.sectorView n d).expand (a.sector n d)) u + s d + loss*n + ε*n
  linarith only [hu,hs d]

variable {R Y : Type} [CommRing R] [Fintype Y]
    {p : ℕ} [hp : Fact p.Prime] {D : LocalData R K p} {t : ℝ}

omit [Finite L] [Finite X] hp in
private lemma raised (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ)
    (a r : Y → Pair) (z : Y → Signal R L X) (b : Y → Signal R L X × Signal R L X) :
    grid D.φ t (tilt T ρ γ 1) (fun i => shift D.beta (a i)) (fun i => shift D.beta (r i)) z p b =
      { grid D.φ t T a r z p b with score :=
        (tilt (system T a r z) (Sum.elim ρ (fun _ : Y => D.beta))
          (Sum.elim γ (fun _ : Y => D.beta)) 1).score t } := by
  let A := system (tilt T ρ γ 1) (fun i => shift D.beta (a i)) (fun i => shift D.beta (r i)) z
  let B := tilt (system T a r z) (Sum.elim ρ (fun _ : Y => D.beta))
          (Sum.elim γ (fun _ : Y => D.beta)) 1
  have row : A.row = B.row := by
    funext i
    cases i with
    | inl _ => rfl
    | inr i =>
      change shift D.beta (r i) = shift (1*D.beta) (r i)
      rw [one_mul]
  have tap : (A.loc : T.I ⊕ Y → Pair) = B.loc := by
    funext i
    cases i with
    | inl _ => rfl
    | inr i =>
      change shift D.beta (a i) = shift (1*D.beta) (a i)
      rw [one_mul]
  refine Graded.ext rfl (funext fun i => ?_) (funext fun i => ?_) ?_ rfl
  · cases i <;> rfl
  · cases i <;> rfl
  · change (A.score t : Deg (X ⊕ Y) (T.I ⊕ Y) →+ ℝ) = B.score t
    apply AddMonoidHom.ext
    intro d
    simp only [Bose.score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,row,tap]
    rfl

include cover in
theorem grid_price [CharZero K] (hs : D.Scalar t P H)
    (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ)
    (valid : ∀ i, payable D P t ρ (γ i) (T.tap i))
    (a r : Y → Pair) (x : Y → L → R) (U : Y → X)
    (d₀ d₁ : Y → Signal R L X)
    (hd₀ : ∀ i, payable D P t ρ 0 (d₀ i))
    (splits : ∀ i, d₀ i+d₁ i = Signal.C (x i))
    (hρ : ∀ i, ρ (U i) = D.beta) (hx : ∀ i l, (p:R) ∣ x i l ^ p - x i l) :
    hot.graded (grid D.φ t (tilt T ρ γ 1)
      (fun i => shift D.beta (a i)) (fun i => shift D.beta (r i))
      (fun i => Signal.C (x i)-Signal.var (U i)) p (fun i => (d₀ i,d₁ i))) ≤
    cold.graded (grid D.φ t T a r
      (fun i => Signal.C (x i)-Signal.var (U i)) p (fun i => (d₀ i,d₁ i))) +
        value G ((Nat.card Y:ℝ)*((p:ℝ)-1)*D.beta/t) := by
  rw [raised]
  let z (i : Y) : Signal R L X := Signal.C (x i)-Signal.var (U i)
  refine graded_loss hot cold cover _ ((system T a r z).score t)
    (debit (Sum.elim ρ (fun _ : Y => D.beta)) (Sum.elim γ (fun _ : Y => D.beta)) t)
    _ (grid_paid hs T ρ γ valid a r x U d₀ d₁ hd₀ splits hρ hx) ?_
  intro d
  have eq := tilt_score (t:=t) (system T a r z) (Sum.elim ρ (fun _ : Y => D.beta))
    (Sum.elim γ (fun _ : Y => D.beta)) 1 d
  rw [one_mul] at eq
  exact eq_sub_iff_add_eq.mp eq

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
