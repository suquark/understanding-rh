module
public import RH.Bounds.Choices.PeakJoint

/-! Fix the temperature before searching. Enumerate the remaining pair of
indices. Every accepted prefix forces any valid answer above the upper
endpoint, without any assumption on the opposing upper estimate. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Temperatures
open RationalOnly Issue Residue

namespace Peak

open CommonRow

variable (P : Plan) (jobs : ℕ → Demand)
    {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) (Z : Kit K)
    {J : ℕ → Type} (R : ∀ k, J k → Unified.Row K → ℝ)
    (book : ∀ k : ℕ, 0 < k → Listing w Z (R k) (P.rows k))
    {A C : Unified.Row K → ℝ} {c d : ℝ}

def Fixed (k : ℕ) : Prop :=
  ∀ᶠ B in atTop, ∀ᶠ N in atTop, certify P k B N jobs = true

def Offered (k : ℕ) : Prop := ∀ a ∈ (jobs k).val, ∀ s ∈ a.snd.jobs, s.Ready

theorem stage_at {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
    (primary : ℕ → ℕ → Residue.Sweep q) (aux : ℕ → ℕ → Residue.Sweep p)
    (k : ℕ) (done : ∀ r : ℕ, (primary k r).Ready ∧ (aux k r).Ready)
    (r : ℕ) : Offered (stages primary aux r) k := by
  intro a h s hs
  by_cases same : q = p
  · subst q
    rw [stages,dite_eq_left rfl] at h
    replace h := List.mem_singleton.mp h
    subst a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact (done r).1
    · exact (done r).2
  · simp only [stages,dite_eq_right same,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · rw [List.mem_singleton.mp hs]
      exact (done r).1
    · rw [List.mem_singleton.mp hs]
      exact (done r).2

include book in
theorem fixed_left {k : ℕ} (hk : 0 < k) (r : Offered jobs k)
    (ha : ∀ x, |P.left.eval (Claim.old w x) - (A x - c)| ≤ slack.val)
    (ge : Costs (plus Z) (fun (_ : Unit) => A) (R k) c) :
    Fixed P jobs k := by
  filter_upwards [lower_box (book k hk) ha ge,Demand.sufficient r] with B hB t
  have fail : ∀ᶠ x in plus Z, ¬ holdsAt w (leftFail P.left (P.rows k B)) x := by
    filter_upwards [hB.2] with x h
    rw [holdsAt,Test.rename_ok,left_ok]
    exact h
  filter_upwards [detected w _ fail,t] with N yes enough
  have nonempty : (P.rows k B).isEmpty = false := by
    have ne := hB.1
    cases e : P.rows k B with
    | nil => exact (ne e).elim
    | cons => rfl
  rw [certify,barred,nonempty,yes,enough]
  rfl

variable (k floor : ℕ)

def exercise (u : ℕ) : Bool :=
  decide (floor ≤ u.unpair.1 ∧ floor ≤ u.unpair.2) &&
    certify P k u.unpair.1 u.unpair.2 jobs

theorem exists_pair (ok : Fixed P jobs k) : ∃ u, exercise P jobs k floor u = true := by
  obtain ⟨B,hB,t⟩ := ((eventually_ge_atTop floor).and ok).exists
  obtain ⟨N,hN,l⟩ := ((eventually_ge_atTop floor).and t).exists
  refine ⟨Nat.pair B N,?_⟩
  simpa only [exercise,Nat.unpair_pair,Bool.and_eq_true,decide_eq_true_eq] using
      And.intro (And.intro hB hN) l

def selectPair (ok : Fixed P jobs k) :=
  Nat.find (exists_pair P jobs k floor ok)

theorem selected_pair (ok : Fixed P jobs k) :
    let u := selectPair P jobs k floor ok
    (floor ≤ u.unpair.1 ∧ floor ≤ u.unpair.2) ∧
      certify P k u.unpair.1 u.unpair.2 jobs = true ∧
        ∀ t < u, exercise P jobs k floor t = false := by
  intro u
  have e : exercise P jobs k floor u = true := Nat.find_spec (exists_pair P jobs k floor ok)
  rw [exercise,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1,e.2,fun _ h => Bool.eq_false_iff.mpr (Nat.find_min
    (exists_pair P jobs k floor ok) h)⟩

end Peak
end ExactPrice.Temperatures
end
