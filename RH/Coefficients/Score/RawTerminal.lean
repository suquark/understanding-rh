module
public import RH.Coefficients.Score.RawRows
public import RH.Coefficients.Payments.SectorIntegral
public import RH.Coefficients.Payments.SectorScalar

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel Score
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
variable {R L X I : Type} [CommRing R] [Finite L] [Finite X] [Finite I]

open Certified.RationalRead.LocalBound.FiniteDemand

variable {P H : AbsoluteValue K ℝ} (hot : Family G P (id : Plane → Plane))
  (cold : Family G H (id : Plane → Plane))
variable {p : ℕ} {D : LocalData R K p} {t : ℝ}

theorem weighted_graded
    (cover : hot.Covers cold (D.fraction t))
    (a : Graded K L X I) (s : Deg X I →+ ℝ) (w : Deg X I →+ ℝ)
    (hi : ∀ l d, P (a.coeff l d) ≤ Real.exp (w d))
    (hs : ∀ d, a.score d + (1-D.fraction t)*w d = s d) :
    hot.graded a ≤ cold.graded {a with score := s} := by
  change Costs G _ _ 0
  rintro ⟨⟨n,d⟩,hn,hne⟩ ε he
  change 0 < n at hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  refine ⟨{⟨⟨n,d⟩,hn,hne⟩},?_⟩
  have live := (not_congr ((a.sectorView_separates n d).expand_eq_zero _)).mpr hne
  have bound (i) : P ((a.sectorView n d).expand (a.sector n d) i) ≤ Real.exp (w d) := by
    by_cases e : i ∈ Set.range (a.sectorView n d).encode
    · obtain ⟨u,rfl⟩ := e
      rw [(a.sectorView_separates n d).expand_encode, Graded.sector, map_prod]
      have hw : (∑ i, w (u.2 i)) = w d := by rw [← map_sum,u.2.sum_eq]
      refine le_trans (Finset.prod_le_prod₀ (fun _ _ => P.nonneg _) (fun i _ => hi (u.1 i) (u.2 i))) ?_
      rw [← Real.exp_sum,hw]
    rw [View.expand_of_notMem _ _ e, map_zero]
    exact (Real.exp_pos _).le
  filter_upwards [cover _ _ live (w d) bound (mul_pos he hp)] with u hu
  refine ⟨_,Finset.mem_singleton_self _,?_⟩
  simp only [grade,add_zero]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  change hot.real _ _ u + a.score d ≤ cold.real (a.sectorView n d).layout
    ((a.sectorView n d).expand (a.sector n d)) u + s d + ε * n
  linarith only [hu,hs d]

set_option maxHeartbeats 340000 in
theorem weighted_bose (h : D.Scalar t P H)
    (cover : hot.Covers cold (D.fraction t))
    (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ) (w : BoseWeight K L X)
    (ht : ∀ i, payable D P t ρ (γ i) (T.tap i))
    (hw : ∀ l, Pays P (fun i => ρ i / t) 0 (w l)) :
    hot.bose D.φ t (tilt T ρ γ 1) w ≤ cold.bose D.φ t (tilt T ρ γ (D.fraction t)) w := by
  refine hot.weighted_graded cold cover { (T.map D.φ).graded t w with score := ((tilt T ρ γ 1).score t) } ((tilt T ρ γ (D.fraction t)).score t) (debit ρ γ t) ?_ ?_
  · intro l d
    change P (((T.map D.φ).graded t w).coeff l d) ≤ _
    erw [Bose.graded_coeff, Bose.powers_map]
    have u := ((hw l).mul h.ultra (payable.powers h.ultra ht d.2 l)) d.1
    rw [zero_add] at u
    exact u
  intro d
  change Deg X T.I at d
  change (tilt T ρ γ 1).score t d + _ = _
  have e (θ x r : ℝ) : x - 1*r + (1-θ)*r = x - θ*r := by ring
  exact ((congrArg (· + (1-D.fraction t) * debit ρ γ t d) (Score.tilt_score T ρ γ 1 d)).trans
    (e _ _ _)).trans (Score.tilt_score T ρ γ (D.fraction t) d).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
