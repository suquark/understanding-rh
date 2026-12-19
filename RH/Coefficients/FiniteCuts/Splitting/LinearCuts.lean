module
public import RH.Coefficients.FiniteCuts.Splitting.Registry

/-! Realize simultaneously every cut requested by a polynomial.
Only the nonzero terms of its label-by-monomial expansion enter the bound. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {T : Catalogue R L X} {p m a b : ℕ} {S U : Scene T}
variable {lines : J → Line} {z : ℕ → S.Val} {n : ℕ}

omit [Fintype L] [Encodable L] in
def evalLinear (z : ℕ → S.Val) : Form R L →ₗ[R] S.Val :=
  LinearMap.pi fun q => (evaluate z q).toLinearMap

def need (c : J) (x : Form R L) :=
  ((basis R L).repr x).support.sup (fun i => idOf c i + 1)

theorem Ready.query (r : Ready S p m lines z n) (c : J) (x : Form R L)
    (hn : need c x ≤ n) :
    Division S p m (lines c) (valAt z x)
      (valAt z (takeLeft R L c x)) (valAt z (takeRight R L c x)) := by
  let B := basis R L
  let a := B.repr x
  let I := a.support
  have e : ∀ i : ↥I, Division S p m (lines c) (valAt z (B i))
      (valAt z (takeLeft R L c (B i))) (valAt z (takeRight R L c (B i))) := by
    intro i
    have hi : idOf c i.val + 1 ≤ need c x :=
      Finset.le_sup (f:= fun j => idOf c j + 1) i.property
    have h := r.registered c i.val (lt_of_lt_of_le (Nat.lt_succ_self _) (hi.trans hn))
    change Division _ _ _ _ _ (valAt z (B i - takeRight R L c (B i))) _
    have hr : valAt z (takeRight R L c (B i)) = z (idOf c i.val) := by
      rw [show takeRight R L c (B i) = MvPolynomial.X (idOf c i.val) from right_on_basis (R:=R) c i.val]
      funext q
      simp only [valAt,evaluate,aevalTower_X]
    rw [show valAt z (B i - takeRight R L c (B i)) =
      valAt z (B i) - valAt z (takeRight R L c (B i)) from funext fun q => map_sub (evaluate z q) (B i) (takeRight R L c (B i)),hr]
    exact h
  have eq : ∀ F : Form R L →ₗ[R] S.Val, (∑ i : ↥I, a i • F (B i)) = F x := by
    intro F
    have h0 := congrArg F (B.linearCombination_repr x)
    rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at h0
    rw [← h0]
    simp only [map_smul]
    exact Finset.sum_attach I (fun i => a i • F (B i))
  have h := Division.combination e (fun i => a i)
  have q := eq (evalLinear z)
  have l := eq ((evalLinear z).comp (takeLeft R L c))
  have b := eq ((evalLinear z).comp (takeRight R L c))
  change Division _ _ _ _ (∑ i : ↥I, a i • evalLinear z (B i))
    (∑ i : ↥I, a i • ((evalLinear z).comp (takeLeft R L c)) (B i))
    (∑ i : ↥I, a i • ((evalLinear z).comp (takeRight R L c)) (B i)) at h
  rw [q,l,b] at h
  exact h


end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
