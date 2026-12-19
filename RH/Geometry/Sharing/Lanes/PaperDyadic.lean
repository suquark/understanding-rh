module
public import RH.Geometry.Sharing.Lanes.PaperBounded
@[expose] public noncomputable section
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {Ω : Type*} {α β γ : Type} {G : Filter Ω}
variable {A : α → Ω → ℝ} {B : β → Ω → ℝ} {C : γ → Ω → ℝ} {c d : ℝ}
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
namespace Panel

/-- Two recurrences with the same additive term differ by at most M/2^n
after n steps, for every prescribed finite accuracy. -/
theorem dyadic_le {D : Type} (F H : D → Panel G) {P : Panel G}
    (hp : Bounded P) (d : D → D)
    (hF : ∀ x, F (d x) + P = F x + F x)
    (hH : ∀ x, H (d x) + P = H x + H x)
    (hi : ∀ x, F x ≤ H x + P) (x : D) :
    F x ≤ H x := by
  obtain ⟨M,hm⟩ := hp.2
  have step (n : ℕ) (x : D) : (2^n : ℕ) • F x ≤ (2^n : ℕ) • H x + P := by
    induction n generalizing x with
    | zero => simpa using hi x
    | succ n ih =>
      rw [pow_succ,mul_smul,mul_smul,two_smul,two_smul,←hF,←hH,nsmul_add,nsmul_add,
        add_right_comm _ _ P]
      exact add_le_add_left (ih (d x)) _
  refine le_eps (fun ε he => ?_)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M / ε) (by norm_num : (1:ℝ) < 2)
  have h : M ≤ (↑(2 ^ n : ℕ) : ℝ) * ε := by
    push_cast
    exact ((div_lt_iff₀ he).mp hn).le
  apply nsmul_le (show 0 < (2^n : ℕ) by positivity)
  rw [nsmul_add,nsmul_value]
  exact (step n x).trans (add_le_add_right (hm.trans (value_le h)) _)

end Panel
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
