module
public import RH.Certificates.Tables.ReadJobs

/-! One integer reads one candidate. The finite boundary, prime and
matrix checks do not rely on an enumeration of all smaller matrices. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Certified.Watch OneTarget Filter
namespace Certified.RationalRead.Sparse

scoped instance rawCode : Encodable RawCode := Encodable.ofEquiv _ Job.rawEquiv

scoped instance primeCode : Encodable Nat.Primes :=
  inferInstanceAs (Encodable {p : ℕ // p.Prime})

scoped instance finsets {A : Type} [Encodable A] : Encodable (Finset A) :=
  let _ : LinearOrder A := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  Encodable.ofLeftInverse (fun x : Finset A => x.sort (· ≤ ·)) List.toFinset (by simp)

scoped instance kernelCode {S A : Type} [Encodable S] [Encodable A] {a b : ℕ} :
    Encodable (Kernel S (Fin a) (Fin b) A) :=
  Encodable.ofLeftInverse (α := Σ m : ℕ, (Fin m → S) ×
      (Fin m → Fin a → Fin b → A) × A)
    (fun u => ⟨u.m,u.site,fun j x y => u.factor j (x,y),u.scalar⟩)
    (fun ⟨m,s,t,c⟩ => ⟨m,s,fun j x => t j x.1 x.2,c⟩)
    (fun _ => rfl)

abbrev RuleCode :=
  Unit ⊕ (Σ x : RawCode, Fin x.n) ⊕ (RawCode × RawCode) ⊕ (RawCode × ℚ) ⊕
    (Σ x y : RawCode, Kernel Grid (Fin x.n) (Fin y.n)) ⊕
    (Σ x : RawCode, (Fin x.n → ℚ) × (Σ m : ℕ, Fin m → Grid))

def encodeRule : PrimeRule → RuleCode
  | .one => .inl ()
  | .bounds x i => .inr (.inl ⟨x,i⟩)
  | .product x y => .inr (.inr (.inl (x,y)))
  | .scalar x c => .inr (.inr (.inr (.inl (x,c))))
  | .kernel x y f => .inr (.inr (.inr (.inr (.inl ⟨x,y,f⟩))))
  | .binary x z m f => .inr (.inr (.inr (.inr (.inr ⟨x,z,m,f⟩))))

def unpackRule : RuleCode → PrimeRule
  | .inl _ => .one
  | .inr (.inl ⟨x,i⟩) => .bounds x i
  | .inr (.inr (.inl (x,y))) => .product x y
  | .inr (.inr (.inr (.inl (x,c)))) => .scalar x c
  | .inr (.inr (.inr (.inr (.inl ⟨x,y,f⟩)))) => .kernel x y f
  | .inr (.inr (.inr (.inr (.inr ⟨x,z,m,f⟩)))) => .binary x z m f

scoped instance primeRule : Encodable PrimeRule :=
  Encodable.ofLeftInverse encodeRule unpackRule (by intro r; cases r <;> rfl)

end Certified.RationalRead.Sparse
end
