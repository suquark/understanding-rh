module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SoupFast

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev Invoc := s.Header × s.Cables

abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := (fin _).prod bool
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec

end Scale

namespace Host

variable {s : Scale}

/-- Uncurried. -/
def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c

/-- Local tensors are simple deterministic bounded signed tables. -/
structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run

end Host

namespace Soup
variable {s : Scale}

/-- Pin the exponent at −i by posting both signs of the exponent plus i.
The exterior site with the all-zero name supplies i exactly once. -/
def signs (v : ℤ) (b : Bool) : ℤ := if b then v else -v

abbrev PinCoord (A : Soup s) := A.Coord ⊕ Bool

def pinRow (A : Soup s) (r : A.Row) : A.PinCoord → ℤ :=
  Sum.elim (A.charge r) (signs (A.exp r))

open Classical in
def pinExt (A : Soup s) (h : s.Header) : A.PinCoord → ℤ :=
  Sum.elim (A.extCharge h.1 h.2.1)
    (if h.1 = (fun _ => false) then signs h.2.2.1.val else 0)

def pinLimit (A : Soup s) : A.PinCoord → Bool :=
  Sum.elim A.threshold (fun _ => false)

/-- A verifier receives rows and the addresses to which they send charges.
The row capacity equals the number of ordinary slots. The host never
tests longer lists, and the pinned exponent already lies in the permitted
interval. No implication from arbitrary charges to validity is needed. -/
structure Listing (A : Soup s) (w k : ℕ) where
  capacity : A.cap = s.N * s.B (peak - gap/10)
  rowFmt : Codec A.Row
  coord : Codec A.PinCoord
  row_fast : rowFmt.Fast w k
  coord_len : coord.len ≤ k
  threshold_easy : Bit w coord.src k A.pinLimit
  weight_easy : Digits w rowFmt.src k A.weight
  rowEm : coord.Emissions w rowFmt.src k A.pinRow (Fin k)
  extEm : coord.Emissions w s.headerCodec.src k A.pinExt (Fin k)

def Listed (A : Soup s) := Nonempty (A.Listing (s.B 30000) (s.B (10^600)))

end Soup

def ListedPhase (s : Scale) : Prop :=
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.Listed ∧ ∀ x, Near (1/4) (A.val x) (B.val x)

def ListedHost : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.Listed → ∃ x, F.val x = 1 + S.val x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
