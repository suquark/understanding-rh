import RH.Digits.Rows.BinomialRow
import RH.Digits.Arithmetic.OneCompute

/-! A row has one free integer. The parameter h counts the terms kept
in the binomial expansion. Both endpoint values use the same rows. -/
namespace UniformDigits.Weight
open Finset BinomialRow OnePolynomial

section
variable {R : Type*} [CommRing R]

def factor (m h : ℕ) (x : R) (n : ℕ) : R :=
  if h = m then (1 + (-1)^n)*x - 1 else -1

noncomputable def core (m h : ℕ) (Γ x A : R) (S C : ℕ → R) : R :=
  ∑ n ∈ Ico (K m h) (r m h + 1), (b m h n : R) * Γ ^ (r m h - n) *
    (S n + factor m h x n * part A h C n)

end

/-- Two cuts of the same integer. The three outputs are the difference
of the first pieces, the lower remainder and the upper first piece. -/
def triple (z : ℤ) (s : OneCompute.Cuts) (k : Fin 3) : ℤ :=
  match k with
  | 0 => (s.left : ℤ) - s.root
  | 1 => z - s.left
  | 2 => s.root

namespace Program
open OneCompute (Input Fan Answer picks cut)
abbrev Params := OneParameters.Input

variable (v : Params) (w : Input)

def gamma : ℤ := 2 ^ v.ν
def expo : ℕ := v.ν * r v.m v.h
def den : ℤ := 2 ^ expo v

def L : ℤ := gamma v * w.x + w.A

def S (n : ℕ) : ℤ :=
  if n = 0 then w.y else if n < r v.m v.h then (w.pick (n-1) : ℤ) else 0

def prior (n : ℕ) : ℤ :=
  ∑ a ∈ range n, OneCompute.choose n a * (-(L v w))^(n-a) * S v w a

def C (n : ℕ) : ℤ := prior v w n + S v w n

def subtotal (n : ℕ) : ℤ :=
  ∑ k ∈ range v.h, OneCompute.choose n k * (w.A : ℤ)^k * C v w (n-k)

def gain : ℤ :=
  let W := OneCompute.weights v.m v.h
  ∑ n ∈ Ico (K v.m v.h) (r v.m v.h + 1), OneCompute.read W n *
    gamma v ^ (r v.m v.h - n) *
    (S v w n + factor v.m v.h w.x n * subtotal v w n)

def input (n : ℕ) : ℤ :=
  if n = r v.m v.h then gain v w - den v * w.x * w.y else -prior v w n

def split (n : ℕ) : ℤ × ℤ :=
  cut (input v w n) (w.pick (n-1))

def firstEnd : ℤ := w.pick (r v.m v.h - 1)
def value (a : ℕ) : ℤ :=
  if a = 0 then w.x * w.y else gain v w - den v * w.x * w.y

def f (t : Fan) : ℤ := ((picks t 0).left : ℤ) - (picks t 0).root
def e (t : Fan) : ℤ := firstEnd v w - (picks t 1).left

def leaf (t : Fan) (a : ℕ) (k : Fin 3) : ℤ :=
  triple (value v w a) (picks t a) k

/-- Keep the two signed differences and the integer for the prime test.
    No division is performed on a single pair. -/
def finish (j d : ℕ) (xy v f e : ℤ) : Answer :=
  ⟨[xy,v], f, e, (2 : ℤ)^j * f - 2^(j-d)*e⟩

/-- The parameter e here is the signed sum in the destination lane. -/
def correction (j d : ℕ) (e : ℤ) : ℤ :=
  -(2^(j-d) * (e % (2 * 2^d)))

/-- z and e use the same permutation and signs. The division is exact. -/
def digit (j d : ℕ) (z e : ℤ) : ℤ :=
  (z - correction j d e) / 2^j

def run (t : Fan) : Answer :=
  finish v.j (expo v) (w.x*w.y) (value v w 1) (f t) (e v w t)

end Program
end UniformDigits.Weight
