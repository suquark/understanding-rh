import RH.Digits.Correction.WeightBinaryReadOutput
import RH.Digits.Holdings.WeightTableView

/-!
The price argument uses the actual integer program for each selected
pair. Its only additional record is the shared first label at
the specified speed. The permutation is read before choosing the
positive input lane, independently at every assignment.
-/

namespace UniformDigits.Weight.Read
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter BinaryRead
open BinaryCompute (Params)
open Table (Terms records holds)
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type*} {μ : Filter Ω} {I G : Type} {n : ℕ}
    {J : Ice μ (ZMod 2)} {W : View Plane I} {v : Params}

/-- Holds at one site suffice for the segment from the origin. -/
theorem Available.atPoint (J : Ice μ (ZMod 2)) {x : I → G} {a : Plane}
    (h : W.center.Holds a x) : Available J W (Cell.seg a) x :=
  Available.at_site J h

/-- The extra copies at one position. An identical copy can serve all
products containing the same first input. -/
def Aux (J : Ice μ (ZMod 2)) (T : Terms v n I) (W : View Plane I) : Prop :=
  ∀ b i k, Available J W (Cell.seg (speed v))
    (fun a => ((T.w b i k a).A : ℤ))

/-- Negative values and the assignment-dependent permutation are both
handled on the common output segment. -/
theorem terms (J : Ice μ (ZMod 2)) (T : Terms v n I)
    (geo : Bool → Fin T.count → Fin n → BinaryChoice.Geometry (BinaryChoice.layout v))
    (record : ∀ b i k, records (geo b i k) (T.w b i k) (T.t b i k) ≤ W)
    (perm : W.center.Holds axis T.π) (aux : Aux J T W) (k : Fin n) :
    Available J W (Cell.seg axis) (T.E k) := by
  let M := 2 * Program.den v
  let rem (b : Bool) (i : Fin T.count) (r : Fin n) (a : I) :=
    (T.answer b i r a).e % M
  have one (b : Bool) (i : Fin T.count) (r : Fin n) :
      Available J W (Cell.seg axis) (rem b i r) := by
    have h : Holds v (BinaryChoice.Order.chart (geo b i r).forward (plane J v (le_refl W)))
        (T.w b i r) (T.t b i r) :=
      holds (geo b i r) (v := v) (H := atBase J W (two v))
        (record b i r) (support J W) (readVertices J W)
    exact pair (geo b i r).forward h (aux b i r)
  have branch (b : Bool) (r : Fin n) :
      Available J W (Cell.seg axis) (fun a => ∑ i, rem b i r a) :=
    (Available.tuple (z := fun i => rem b i r) (one b · r)).map (fun row => ∑ i, row i)
  have pos : Available J W (Cell.seg axis)
      (fun a => ∑ i, rem true i ((T.π a).symm k) a) :=
    (Available.atPoint J perm).compute
      (Available.tuple (z := fun r a => ∑ i, rem true i r a) (branch true))
      (fun π row => row (π.symm k))
  refine (pos.compute (branch false k)
    (fun x y => -(2^(v.j-Program.expo v) * ((x-y) % M)))).congr ?_
  intro a
  change _ = -(2^(v.j-Program.expo v) * (T.signed OneCompute.Answer.e k a % M))
  unfold Table.Terms.signed
  dsimp [rem]
  rw [Int.sub_emod, ← Finset.sum_int_mod, ← Finset.sum_int_mod, ← Int.sub_emod]

end
end UniformDigits.Weight.Read
