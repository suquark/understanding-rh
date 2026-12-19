module
public import RH.Digits.Corrections.Evaluate.ClockEvaluate
public import RH.Digits.Recovery.Splitting.Compose
public import RH.Digits.Recovery.Splitting.Binary

/-! At an arithmetic clock gate, the input is held at the origin.
The same binary splitting procedure handles the initial value and
each multiplication by a letter. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan Fan.IntegerPad Birth NumberField Realization Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {p : Params} {n : ℕ}

def divide (B : ℕ) (dirs : Route.Directions n) : Program (Bin n → ℤ) :=
  (Route.full dirs).run ((4:ℚ)^(B^50)) ∅

noncomputable def walls (p : Params) (f : Fan n) (i : Bin n) : Cell :=
  Cell.hull ((f.sides i).biUnion (tips (Q p)))

theorem fan_ready {U : ℕ} (hU : widthCoordCost K ≤ U)
    (hfield : (fieldCut K U:ℝ) ≤ Q p)
    (f : Fan n) (dirs : Route.Directions n) (cert : dirs.Describes f)
    (hcard : (Fintype.card (Bin n):ℝ) ≤ exp ((p.B:ℝ)^4)) :
    (∀ c (P : Plane), P ∉ f.inside c → p.Z * ‖P‖ ≤ (walls p f c).support P) ∧
    Splitter (K:=K) p (fun T c => T.center.HoldsOn (walls p f c)) (divide p.B dirs) := by
  have lb : 10000 ≤ Q p := (show (10000:ℝ) ≤ fieldCut K U by
    exact_mod_cast fieldCut_lower K U).trans hfield
  constructor
  · exact fun c P hc => (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)).trans
      (wall_bound lb f c P hc)
  intro S x h h₀ hh hx
  have count : (n:ℝ) ≤ Q p :=
    (Nat.cast_le.mpr (show n ≤ Fintype.card (Bin n) by simp)).trans
      (hcard.trans (cells_le_Q p))
  have eqQ : ((4^(p.B^50):ℚ):ℝ) = Q p := by unfold Q; push_cast; rfl
  have one := fan_output lb eqQ (binary_keyed K hU _ hfield ⟨_,eqQ⟩)
    f dirs cert count S ⊥ ∅ (by rw [Finset.image_empty,Cell.hull_empty]; rfl) x h₀ hh hx
    (by rintro _ rfl; exact S.view.holds_zero _)
  obtain ⟨T,u,fee,y,ok,record⟩ := one
  refine ⟨T,u,fee,y,?_,record⟩
  intro V g
  obtain ⟨sums,seen,bd⟩ := ok V g
  simp only [bot_sup_eq] at seen
  exact ⟨bd,⟨by funext i; rw [Finset.sum_apply]; exact sums i,seen⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
