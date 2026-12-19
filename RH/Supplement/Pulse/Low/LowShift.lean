module
public import RH.Supplement.Places.Calibration.OffsetBound
public import Mathlib.Data.Nat.Sqrt

/-! Enumerate all translations of a given precision consecutively.
The block indexed by r contains 2r+1 choices at spacing 1/(r+1).
A single choice serves the whole list of sites. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open Certified Certified.Watch OneTarget Filter Topology
open ExactPrice
namespace ExactPrice.Offset.Low

def offset (n : ℕ) : Fin (count n.sqrt) :=
  ⟨n - n.sqrt*n.sqrt, by
    have h := Nat.sqrt_le_add n
    unfold count
    omega⟩

def encode {r : ℕ} (i : Fin (count r)) := r*r+i.val

theorem depth {r : ℕ} (i : Fin (count r)) : (encode i).sqrt = r := by
  have h := i.isLt
  unfold count at h
  exact Nat.sqrt_add_eq r (by omega)

noncomputable def move (n : ℕ) : Plane → Plane :=
  Survey.site ∘ ideal (n.sqrt+1) (offset n)

private theorem same {r s : ℕ} (i : Fin (count r)) (j : Fin (count s))
    (e : r = s) (h : i.val = j.val) :
    Survey.site ∘ ideal (r+1) i = Survey.site ∘ ideal (s+1) j := by
  subst s
  rw [Fin.ext h]

theorem at_index {r : ℕ} (i : Fin (count r)) :
    move (encode i) = Survey.site ∘ ideal (r+1) i := by
  apply same _ _ (depth i)
  change encode i - (encode i).sqrt * (encode i).sqrt = i.val
  rw [depth,encode,Nat.add_sub_cancel_left]

theorem bound (n : ℕ) (x : Plane) : dist x (move n x) ≤ Watch.ε n.sqrt :=
  approx le_rfl _ _

theorem precision : Tendsto (fun n : ℕ => Watch.ε n.sqrt) atTop (𝓝 0) := by
  apply ε_zero.comp
  refine tendsto_atTop.2 fun k => ?_
  exact (eventually_ge_atTop (k*k)).mono (fun _ h => Nat.le_sqrt.mpr h)

end ExactPrice.Offset.Low
end
