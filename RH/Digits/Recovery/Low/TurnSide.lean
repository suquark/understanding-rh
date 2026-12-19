module
public import RH.Digits.Recovery.Splitting.SplitVector
public import RH.Digits.Recovery.Signals.CircuitGates

/-! For each permitted pair of sectors multiply the two columns and
split that integer product again. Retain the right factors, all product
columns and the sum of the selected entries. The last multiplication
needs the individual columns as well as the sum. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode

open IntegerPad IntegerPad.Pass NumberField

abbrev Sector (m n : ℕ) (R : Type) := Bin m → Fin n → R
abbrev Table (m n : ℕ) (R : Type) := Bin m × Bin m → Sector m n R
abbrev Side (m n : ℕ) (R : Type) := (Fin n → R) × Sector m n R × Table m n R
abbrev Pairs := ℤ × ℤ

variable {m n : ℕ} {R : Type}

def product [Mul R] [Zero R] (b : ℕ) (x y : Sector m n R) (ij : Bin m × Bin m) :=
  if ExactSites.admit b ij then x ij.1 * y ij.2 else 0

def assemble [AddCommMonoid R] (b d : ℕ) (y : Sector m n R) (z : Table m n R) :
    Side m n R := (ExactSites.packets b d z,y,z)

def work (b n : ℕ) (ij : Bin m × Bin m) : Pass (Vector n) (Sector m n Pairs) :=
  if ExactSites.admit b ij then packets b m (ExactSites.common b) n else single (fun _ => 0)

def sweep (b m n : ℕ) : Pass (Bin m × Bin m → Vector n) (Table m n Pairs) :=
  Pass.ordered (ExactSites.pairs m) (work b n)

def right (b m n d : ℕ) : Pass (Sector m n Pairs × Vector n) (Side m n Pairs) :=
  follow (read (packets b m (ExactSites.upward b) n) Prod.snd)
    (sweep b m n) (fun p y => product b p.1 y) (assemble b d)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

abbrev Pair (K : Type) [Field K] := 𝓞 K × 𝓞 K

def chart (K : Type) [Field K] [NumberField K] [IntegralChart K] :
    Pair K →+* Pairs where
  toFun := double (chartIntegral K)
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' a b := Prod.ext (map_mul _ a.1 b.1) (map_mul _ a.2 b.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' a b := Prod.ext (map_add _ a.1 b.1) (map_add _ a.2 b.2)

def printed (s : Side m n (Pair K)) : Side m n Pairs :=
  (vector s.1,entries vector s.2.1,entries (entries vector) s.2.2)

theorem vector_zero : vector (K:=K) (n:=n) 0 = 0 :=
  map_zero ((chart K).compLeft (Fin n))

theorem sector_zero : entries (ι:=Bin m) (vector (K:=K) (n:=n)) 0 = 0 :=
  funext fun _ => vector_zero

theorem vector_product (b : ℕ) (x y : Sector m n (Pair K)) (ij : Bin m × Bin m) :
    product b (entries vector x) (entries vector y) ij = vector (product b x y ij) := by
  unfold product
  split
  · exact (map_mul ((chart K).compLeft (Fin n)) _ _).symm
  · exact vector_zero.symm

theorem save (b d : ℕ) (y : Sector m n (Pair K)) (z : Table m n (Pair K)) :
    assemble b d (entries vector y) (entries (entries vector) z) = printed (assemble b d y z) := by
  refine Prod.ext ?_ rfl
  change ExactSites.packets b d (entries (entries vector) z) =
    (chart K).compLeft (Fin n) (ExactSites.packets b d z)
  simp only [ExactSites.packets,map_sum]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
end
