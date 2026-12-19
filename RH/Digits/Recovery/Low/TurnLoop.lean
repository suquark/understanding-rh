module
public import RH.Digits.Recovery.Low.TurnSide

/-! A stage stores a fixed lower vector, the current upper vector,
and the two tables of fixed factors. Each multiplication also returns
its two right factors and every product at every sector. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open IntegerPad IntegerPad.Pass NumberField

abbrev Start (n : ℕ) (R : Type) := Equiv.Perm (Fin n) × (Fin n → R)
abbrev Frame (m n : ℕ) (R : Type) :=
  ((Fin n → R) × (Fin n → R)) × (Sector m n R × Sector m n R)
abbrev Finish (m n : ℕ) (R : Type) :=
  Frame m n R × (Side m n R × Side m n R)

variable {m n : ℕ} {R : Type}

def swapPair (a : (Fin n → R) × (Fin n → R)) (c : Sector m n R × Sector m n R) :
    Frame m n R := ((a.2,a.1),c)

def start (b m n : ℕ) : Pass (Start n Pairs) (Frame m n Pairs) :=
  let paired : Pass (Vector n × Vector n) (Sector m n Pairs × Sector m n Pairs) :=
    follow (read (packets b m (ExactSites.kin b) n) Prod.fst)
      (packets b m (ExactSites.downward b) n) (fun z _ => z.2) Prod.mk
  follow (read (gap b n) (fun a : Start n Pairs => a.2 ∘ a.1.symm))
    paired (fun a z => (a.2,z.2)) swapPair

def feed (π : Equiv.Perm (Fin n)) (f : Frame m n R) :=
  ((f.2.1, f.1.2 ∘ π),(f.2.2, f.1.2))

def advance (b d : ℕ) (p : Pass (Start n Pairs) (Frame m n Pairs)) :
    Pass (Start n Pairs) (Finish m n Pairs) :=
  follow p (both (right b m n (d+1))) (fun a z => feed a.1 z) Prod.mk

def difference [Sub R] (π : Equiv.Perm (Fin n)) (endData : Finish m n R) :=
  fun i => endData.2.1.1 (π.symm i) - endData.2.2.1 i

def replace (endData : Finish m n R) (g : (Fin n → R) × (Fin n → R)) :
    Frame m n R := ((endData.1.1.1, g.1),endData.1.2)

def again (b : ℕ) (p : Pass (Start n Pairs) (Finish m n Pairs)) :
    Pass (Start n Pairs) (Frame m n Pairs) :=
  follow p (gap b n) (fun a w => difference a.1 w) replace

def run (b m n : ℕ) : ℕ → Pass (Start n Pairs) (Frame m n Pairs)
  | 0 | 1 => start b m n
  | d+2 => again b (advance b (d+1) (run b m n (d+1)))

def final (b m n d : ℕ) : Pass (Start n Pairs) (Finish m n Pairs) :=
  advance b d (run b m n d)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

def frame (a : Frame m n (Pair K)) : Frame m n Pairs :=
  (double vector a.1, double (entries vector) a.2)

def finish (a : Finish m n (Pair K)) : Finish m n Pairs :=
  (frame a.1, double printed a.2)

theorem difference_ok (π : Equiv.Perm (Fin n)) (a : Finish m n (Pair K)) :
    difference π (finish a) = vector (difference π a) :=
  funext fun _ => (map_sub (chart K) _ _).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
end
