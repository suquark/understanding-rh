-- Modified for the binary construction. See NOTICE.
import RH.Digits.Assembly.WholeBase
import Mathlib.Logic.Encodable.Pi

/-!
Encode a permutation by its two mutually inverse maps. For each raw
pair, encode the scalar rows including the β choice for the final input,
then the β and α choices for xy and the α choice for the final input. Each position
has one additional independent residue per lane.
-/
namespace UniformDigits.Whole
open BinaryCompute
variable (v : Params) (n : ℕ)

/-- Every position contributes one raw assignment and one independent vector. -/
def enumerate : Finset (Assign v n) := Finset.univ

theorem mem_enumerate (i : Assign v n) : i ∈ enumerate v n := Finset.mem_univ _

end UniformDigits.Whole

namespace UniformDigits.Whole.End
open BinaryCompute

private def invert {n : ℕ} (a : (Fin n → Fin n) × (Fin n → Fin n)) :
    Option (Equiv.Perm (Fin n)) :=
  if h : (∀ i, a.2 (a.1 i) = i) ∧ (∀ i, a.1 (a.2 i) = i) then
    some ⟨a.1,a.2,h.1,h.2⟩ else none

@[instance_reducible] private def perm (n : ℕ) : Encodable (Equiv.Perm (Fin n)) :=
  Encodable.ofLeftInjection (fun p => (p.toFun,p.invFun)) invert fun p => by
    rw [invert,dite_eq_left ⟨p.left_inv,p.right_inv⟩]

@[instance_reducible] private def raw (v : Params) (n : ℕ) : Encodable (Weight.Table.Raw v n) :=
  letI : Encodable (ZMod 2) := Encodable.ofLeftInverse bit fieldBit field_bit
  letI : Encodable (ZMod (2^v.e)) :=
    Encodable.ofEquiv (Fin (2^v.e)) (ZMod.finEquiv _).toEquiv.symm
  letI : Encodable (Masks v n) := inferInstanceAs (Encodable (Fin n → ZMod (2^v.e)))
  letI : Encodable (Pads v n) := inferInstanceAs (Encodable (Masks v n × (Face v → Masks v n)))
  letI : Encodable (Equiv.Perm (Fin n)) := perm n
  letI : Encodable (Weight.Table.Pair.D v) :=
    inferInstanceAs (Encodable (Weight.Table.History v (degree v) × Weight.Table.Pair.Finals v))
  inferInstance

@[instance_reducible] def encode (v : Params) (n : ℕ) : Encodable (Assign v n) :=
  letI : ∀ j : Index v, Encodable (Weight.Table.Raw (atPosition v j) n) := fun j => raw (atPosition v j) n
  letI : Encodable (ZMod (2^v.N)) :=
    Encodable.ofEquiv (Fin (2^v.N)) (ZMod.finEquiv _).toEquiv.symm
  letI : ∀ i : Index v, Encodable (Block v n i) := fun i =>
    inferInstanceAs (Encodable (Weight.Table.Raw (atPosition v i) n × Labels v n))
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (Index v) (Block v n))

def order (v : Params) (n : ℕ) : Fin (Fintype.card (Assign v n)) ≃ Assign v n :=
  letI := encode v n
  Encodable.fintypeEquivFin.symm

def listing (v : Params) (n : ℕ) := List.ofFn (order v n)

theorem listing_ok (v : Params) (n : ℕ) :
    letI : DecidableEq (Assign v n) := @Encodable.decidableEqOfEncodable _ (encode v n)
    (listing v n).Nodup ∧ (listing v n).toFinset = enumerate v n := by
  let := @Encodable.decidableEqOfEncodable _ (encode v n)
  refine ⟨List.nodup_ofFn.mpr (order v n).injective, ?_⟩
  ext i
  exact iff_of_true (List.mem_toFinset.mpr (List.mem_ofFn.mpr ((order v n).surjective i)))
    (mem_enumerate v n i)

end UniformDigits.Whole.End
