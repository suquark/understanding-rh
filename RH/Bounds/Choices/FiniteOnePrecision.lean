module
public import RH.Bounds.Choices.FiniteJoint

@[expose] public section
/-! The lower search needs one finite list at a single tolerance. For
the upper comparison each prescribed row may use its own finite page. -/
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice ExactPrice.RationalOnly ExactPrice.Issue Algebraic
open scoped Classical
noncomputable section
namespace FiniteSheet
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) {Z : Kit K}

open ExactPrice.Temperatures ExactPrice.Temperatures.Peak ExactPrice.CommonRow ExactPrice.Residue
variable {J : Type} {k : ℕ} {target center : Unified.Row K → ℝ}
    {Y : J → Unified.Row K → ℝ} {c d : ℝ}

def Low (Z : Kit K) (target : Unified.Row K → ℝ) (Y : J → Unified.Row K → ℝ) (c : ℝ) :=
  ∃ s : Finset J, ∃ r : Batch Z, ∀ v, Algebraic.Exact r (response v) →
    ∃ i ∈ s, target (response v) ≤ Y i (response v) + c + slack.val

def High (Z : Kit K) (Y : J → Unified.Row K → ℝ) (center : Unified.Row K → ℝ) (d : ℝ) :=
  ∀ i, ∃ r : Batch Z, ∀ v, Algebraic.Exact r (response v) →
    Y i (response v) ≤ center (response v) + d + slack.val

theorem low_input (h : Costs (plus Z) (fun _ : Unit => target) Y c) :
    Low Z target Y c := by
  obtain ⟨s,hs⟩ := h () slack.val positive
  exact ⟨s,((above_plus Z).mp hs).exists⟩

theorem high_input (h : Costs (plus Z) Y (fun _ : Unit => center) d) :
    High Z Y center d := by
  intro i
  obtain ⟨_,hi⟩ := h i slack.val positive
  obtain ⟨r,hr⟩ := ((above_plus Z).mp hi).exists
  exact ⟨r,fun v hv => by obtain ⟨_,_,h'⟩ := hr v hv; exact h'⟩

theorem exact_at (Z : Kit K) [NeBot (plus Z)] (r : Batch Z) :
    ∃ v, Algebraic.Exact r (response v) := by
  by_contra missing
  have no : ∀ᶠ _ in plus Z, False := by
    apply (above_plus Z).mpr
    filter_upwards [eventually_ge_atTop r] with s hs v ok
    exact missing ⟨v,shrink _ hs ok⟩
  exact no.exists.choose_spec

variable (P : Plan)
include w in
theorem low_decision (jobs : ℕ → Demand) (ready : Offered jobs k)
    (pool : Listing w Z Y (P.rows k))
    (ha : ∀ x, |P.left.eval (Claim.old w x) - (target x - c)| ≤ slack.val)
    (lo : Low Z target Y c) : Fixed P jobs k := by
  apply lower w (Z:=Z) P jobs ready
  obtain ⟨s,r,hr⟩ := lo
  obtain ⟨i₀⟩ := pool.inhabited
  filter_upwards [pool.visits i₀,(eventually_all_finset s).mpr (fun i _ => pool.visits i)]
    with b h₀ each
  obtain ⟨_,hf,_⟩ := h₀
  have near : ∀ᶠ x in plus Z, ∀ i ∈ s, ∃ v ∈ P.rows k b,
      |v.eval (Claim.old w x) - Y i x| ≤ slack.val := by
    refine (eventually_all_finset s).mpr ?_
    intro i hi
    obtain ⟨v,hv,e⟩ := each i hi
    filter_upwards [e] with _ h
    exact ⟨v,hv,h⟩
  obtain ⟨t,ht⟩ := ((above_plus Z).mp near).exists
  refine ⟨List.ne_nil_of_mem hf,r ⊔ t,fun win => ?_⟩
  obtain ⟨y,hy,fail⟩ := (solvable w _ _).mp win
  obtain ⟨i,hi,le⟩ := hr y (shrink _ le_sup_left hy)
  obtain ⟨v,hv,e⟩ := ht y (shrink _ le_sup_right hy) i hi
  rw [fails,holdsAt,Test.rename_ok] at fail
  apply (left_ok ..).mpr _ fail
  refine ⟨v,hv,?_⟩
  change P.left.eval (Claim.old w (response y)) < v.eval (Claim.old w (response y)) + _
  linarith only [le,(abs_le.mp e).1,(abs_le.mp (ha (response y))).2,positive]

theorem high_decision (pool : Listing w Z Y (P.rows k))
    (limit : ∀ x, center x + d + 6 * slack.val ≤ P.left.eval (Claim.old w x))
    (hi : High Z Y center d) (b : ℕ) : ∃ r : Batch Z, failedOn w r P k b := by
  have allRows : ∀ᶠ x in plus Z, ∀ f ∈ P.rows k b,
      f.eval (Claim.old w x) + 4 * slack.val ≤ P.left.eval (Claim.old w x) := by
    refine (eventually_all_finite (P.rows k b).finite_toSet).mpr ?_
    intro f hf
    obtain ⟨i,e⟩ := pool.only b f hf
    obtain ⟨r,hr⟩ := hi i
    apply (above_plus Z).mpr
    filter_upwards [eventually_ge_atTop r,(above_plus Z).mp e] with t ht close v hv
    linarith only [hr v (shrink r ht hv),(abs_le.mp (close v hv)).2,limit (response v)]
  obtain ⟨r,hr⟩ := ((above_plus Z).mp allRows).exists
  refine ⟨r,fun v hv => ?_⟩
  rw [fails,holdsAt,Test.rename_ok]
  by_contra miss
  obtain ⟨f,hf,le⟩ := (left_ok ..).mp miss
  exact (hr v hv f hf).not_gt le

end FiniteSheet
end
end
