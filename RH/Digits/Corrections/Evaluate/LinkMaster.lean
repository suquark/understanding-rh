module
public import RH.Digits.Corrections.Evaluate.ClockScale

/-! All late digits have one pair of integers m,B. The size M of each
seed bank may change. None of the seven tests on a correction expression
depends on M. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic

def Common (q m B : ℕ) (e : Tree B (4*m*B)) : Prop :=
  ∀ (M : ℝ) (lo : 1000000 ≤ q) (wide : q ≤ B) (many : B ^ 500 ≤ m)
    (big : 1000 * (q:ℝ) ≤ M) (small : (m:ℝ) ≤ Real.exp B) (cap : M ≤ Real.exp B),
    Correct ⟨q,m,M,B,lo,wide,many,big,small,cap⟩ e

theorem common {p : Params} {e : Tree p.B p.k} (h : Correct p e) :
    Common p.q p.m p.B e := by
  intro M lo wide many big small cap
  exact ⟨h.deg,h.cost,h.homogeneous,h.leaves,h.mass,h.forces,h.criterion⟩

theorem Common.use {p : Params} {e : Tree p.B p.k} (h : Common p.q p.m p.B e) :
    Correct p e :=
  h p.M p.q_lower p.B_lower p.m_lower p.M_lower p.m_upper p.M_upper

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
