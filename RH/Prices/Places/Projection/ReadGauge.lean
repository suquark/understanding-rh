module
public import RH.Prices.Places.Projection.Live

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {K S X : Type} [Field K] [Finite X]

def read (f : Live K S → ℝ) (L : Layout S X) (T : X → K) : WithBot ℝ :=
  if h : T = 0 then ⊥ else ↑(f (Live.of L T h))

variable {f : Live K S → ℝ}

@[simp] theorem read_zero (L : Layout S X) : read f L 0 = ⊥ := by simp [read]

theorem read_of (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    read f L T = ↑(f (Live.of L T ht)) := dite_eq_right ht

/-- A scalar is the coefficient of a one-entry table on the trivial layout. -/
def scalar (S : Type) {c : K} (hc : c ≠ 0) : Live K S :=
  Live.of (.subsingle S Unit) (fun _ => c) (Function.ne_iff.mpr ⟨(),hc⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
