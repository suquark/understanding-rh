module
public import RH.Prices.Sampling.FitBook

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit.Batch
open Menu Tropical
variable {K S : Type} [Field K] {x : Obj K S}

/-- The charge for i is an integral number of copies of Z. -/
def by_power (Z : Menu K S) (i : Menu K S) (b : ℝ) :=
  ∃ n : ℕ, Cert i (Z^n) ∧ (n:ℝ) = b

lemma power_budget (Z : Menu K S) : Budget Cert (by_power Z) where
  one := ⟨0,by rw [pow_zero]; exact Cert.laws.refl _,by simp⟩
  mono := by
    rintro _ _ _ r ⟨j,t,e⟩
    exact ⟨j,Cert.comp r t,e⟩
  mul := by
    rintro _ _ _ _ ⟨j,t,rfl⟩ ⟨k,u,rfl⟩
    exact ⟨j+k,by rw [pow_add]; exact Cert.laws.mul t u,by rw [Nat.cast_add]⟩
  sup := by
    rintro _ _ _ _ ⟨j,t,rfl⟩ ⟨k,u,rfl⟩
    let r := Cert.laws (K:=K) (S:=S)
    exact ⟨max j k,r.sup_le (r.trans t (r.pow_mono _ (le_max_left ..)))
      (r.trans u (r.pow_mono _ (le_max_right ..))),by rw [Nat.cast_max]⟩

/-- Buy every listed option in Y for at most one unit. The inequality
on powers of X imposes a lower price of one on X itself. -/
lemma marked (X Y : Menu K S) (c : Menu K S → ℕ) (cap : ∀ i, Cert i (Y^c i))
    (h : ¬ ∃ k : ℕ, Cert (X^(k+1)) (Y^k)) :
    ∃ r : Book K S, r.Works ∧ r.mark X ∧ r.minimum X = 1 ∧ ∀ i ≤ Y, r.fee i ≤ 1 := by
  let cost (i : Menu K S) := if i ≤ Y then 1 else c i
  let r : Book K S := ⟨(· = X),fun i => cost i,fun _ => 1⟩
  refine ⟨r,?_,rfl,rfl,fun i e => by simp [r,cost,e]⟩
  intro s
  refine ⟨by_power Y,0,X,1,fun i => Nat.cast_nonneg _,power_budget _,?_,?_,?_⟩
  · intro i _
    refine ⟨cost i,?_,rfl⟩
    unfold cost
    split
    · rw [pow_one]
      exact Cert.laws.of_le ‹_›
    exact cap i
  · rintro i _ (eq : i = X)
    subst i
    refine ⟨1,0,?_,(power_budget Y).one,by simp [r]⟩
    rw [mul_one]
    exact Cert.laws.refl _
  · rintro n _ ⟨j,bill,rfl⟩
    rw [one_mul,add_zero,Nat.cast_le]
    by_contra! e
    exact h ⟨j,Cert.comp (Cert.laws.pow_mono _ e) bill⟩

end ShortFit.Batch
end
