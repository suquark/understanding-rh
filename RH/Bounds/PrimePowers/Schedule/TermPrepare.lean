-- Modified for the v2 source cleanup. See NOTICE.
import RH.Bounds.PrimePowers.Balance.TermLocalPair
import RH.Bounds.PrimePowers.Schedule.TermPlan
import RH.Bounds.PrimePowers.Balance.TermOffer

/-! Choose one positive change of scale that fits both finite lists.
The long probe can use the short labels even though the short contribution
to the price is supplied only by the common score. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
namespace RampGeo.Split
open Activation Graded Gain Primes
variable {K : Subfield ℂ} [NumberField K] [PrimeBase K] (Z : Kit K) (i : ℚ →+* K)
  {L : Type} [Fintype L] (V : View Plane L) (S A C : Sensors (𝓞 ℚ) L)
  {l r : ℕ} {x y : ℝ} {d u : A.I → ℝ} {e w : C.I → ℝ}
  {P : ∀ j, Grid l (d j) (u j)} {Q : ∀ j, Grid r (e j) (w j)}
  (plans₁ : ∀ j, Plan (A.tent j) (P j) x)
  (plans₂ : ∀ j, Plan (C.tent j) (Q j) y)

omit [Fintype L] in
private theorem common_scale {M g₁ g₂ : ℝ} (hm : 0 < M) (hg : 0 < g₁) (hf : 0 < g₂) :
    ∃ v : ℝ, 0 < v ∧ (∀ j, v*M*g₁ ≤ ((plans₁ j).r/2)) ∧ (∀ j, v*M*g₂ ≤ ((plans₂ j).r/2)) := by
  let f : Option (A.I ⊕ C.I) → ℝ
    | none => 1
    | some (.inl j) => ((plans₁ j).r/2) / (M*g₁)
    | some (.inr j) => ((plans₂ j).r/2) / (M*g₂)
  let v := Finset.univ.inf' Finset.univ_nonempty f
  have low (j) : v ≤ f j := Finset.inf'_le _ (Finset.mem_univ j)
  refine ⟨v,(Finset.lt_inf'_iff _).mpr ?_,fun j => ?_,fun j => ?_⟩
  · rintro (_|j|j) _
    · exact zero_lt_one
    · exact div_pos (half_pos (plans₁ j).pos) (mul_pos hm hg)
    exact div_pos (half_pos (plans₂ j).pos) (mul_pos hm hf)
  · rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hm hg)).mp (low (some (.inl j)))
  rw [mul_assoc]
  exact (le_div_iff₀ (mul_pos hm hf)).mp (low (some (.inr j)))

set_option maxHeartbeats 1800000 in
theorem prepare_both (D : Finset Nat.Primes) {M g₁ g₂ : ℝ} (hm : M = D.card)
    (one : 1 ≤ M) (hg : 0 < g₁) (hf : 0 < g₂) (hx : 0 < x) (hy : 0 < y)
    (window₁ : ∀ j, (A.tent j).Window (d j) (u j) x)
    (window₂ : ∀ j, (C.tent j).Window (e j) (w j) y)
    (simple₁ : ∀ j, IsEmpty (A.tent j).J) (simple₂ : ∀ j, IsEmpty (C.tent j).J)
    (d₁ : A.I → ℝ) (d₂ : C.I → ℝ)
    (crest₁ : ∀ j, 0 < d₁ j ∧ (A.tent j).f (d₁ j) ≤ (A.tent j).g (d₁ j))
    (crest₂ : ∀ j, 0 < d₂ j ∧ (C.tent j).f (d₂ j) ≤ (C.tent j).g (d₂ j))
    (cp : ∀ j, (P j).Certified D g₁) (cq : ∀ j, (Q j).Certified D g₂)
    (tagA : ∀ b : ℚ, 0 < b → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
      RampTags.Requests V S v A.z (fun j => (P j).ticket (A.tent j) v.resPrime) b)
    (tagBoth : ∀ b : ℚ, 0 < b → ∀ v : FinPlace ℚ, v.resPrime ∈ D →
      RampTags.Requests V (S ++ A) v (A ++ C).z
        (sumTicket (fun j => (P j).ticket (A.tent j) v.resPrime)
          (fun j => (Q j).ticket (C.tent j) v.resPrime)) b) :
    ∃ v : ℝ, ∃ φ₁ : Values plans₁, ∃ φ₂ : Values plans₂,
      let T := group plans₁ φ₁
      let U := group plans₂ φ₂
      let short := T.lower (fun _ => v*g₁)
      let both := (T ++ U).lower (Sum.elim (fun _ => v*g₁) (fun _ => v*g₂))
      0 < v ∧
      (∀ j, 0 < d₁ j ∧ (T.tent j).f (d₁ j) ≤ (T.tent j).g (d₁ j)) ∧
      (∀ j, 0 < d₂ j ∧ (U.tent j).f (d₂ j) ≤ (U.tent j).g (d₂ j)) ∧
      (∀ j t, t ≤ d₁ j → (T.tent j).g t = (T.tent j).row t) ∧
      (∀ j t, t ≤ d₂ j → (U.tent j).g t = (U.tent j).row t) ∧
      (∀ j t, (T.tent j).W t ≤ v*g₁ + x) ∧ (∀ j t, (U.tent j).W t ≤ v*g₂ + y) ∧
      (∀ z : ℝ, 0 < z → Costs (plus Z) (point i V (S ++ (A ++ C)) z)
        (point i V (S ++ both) z) 0) ∧
      ∀ a : ℚ, 0 < a → ∀ᶠ z : ℝ in atTop,
        Scoreable Z i V (S ++ T) D M (v*M) z a (point i V (S ++ short) z) ∧
        Scoreable Z i V (S ++ (T ++ U)) D M (v*M) z a (point i V (S ++ both) z) := by
  have pos := zero_lt_one.trans_le one
  obtain ⟨v,hv,small₁,small₂⟩ := common_scale A C plans₁ plans₂ pos hg hf
  obtain ⟨θ₁,φ₁,_,mean₁,cov₁,rise₁,row₁,top₁,low₁⟩ :=
    prepare_group plans₁ window₁ simple₁ d₁ crest₁ D cp hm one hg hv hx small₁
  obtain ⟨θ₂,φ₂,_,mean₂,cov₂,rise₂,row₂,top₂,low₂⟩ :=
    prepare_group plans₂ window₂ simple₂ d₂ crest₂ D cq hm one hf hv hy small₂
  refine ⟨v,φ₁,φ₂,hv,rise₁,rise₂,row₁,row₂,top₁,top₂,?_⟩
  dsimp only
  rw [Sensors.lower_append,low₁,low₂]
  constructor
  · intro z hz
    refine append_mono Z i V S hz ?_
    rintro (j|j)
    · refine .inr ⟨_,((group plans₁ (start plans₁)).has j).inl _,fun t => ?_⟩
      rcases le_or_gt ((A.tent j).W t) 0 with h|h
      · exact le_max_of_le_right h
      exact le_max_of_le_left ((plans₁ j).anchor _ h)
    refine .inr ⟨_,((group plans₂ (start plans₂)).has j).inr _,fun t => ?_⟩
    rcases le_or_gt ((C.tent j).W t) 0 with h|h
    · exact le_max_of_le_right h
    exact le_max_of_le_left ((plans₂ j).anchor _ h)
  intro a ha
  have ready (p : D) := local_pair Z i V S A C plans₁ plans₂ D p (mul_pos hv pos) ha
    (θ₁ p) (θ₂ p) window₁ window₂ tagA tagBoth (fun j => cov₁ j p) (fun j => cov₂ j p)
  filter_upwards [eventually_all.mpr fun p => (ready p).1.and (ready p).2] with z hz
  exact ⟨offer_short Z i V S plans₁ θ₁ φ₁ hm one mean₁ (fun p => (hz p).1),
    offer_paired Z i V S plans₁ plans₂ θ₁ θ₂ φ₁ φ₂ hm one mean₁ mean₂ (fun p => (hz p).2)⟩

end RampGeo.Split
end
