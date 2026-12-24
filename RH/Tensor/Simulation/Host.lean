module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SoupFast

/-! A local list specifies the row format and the nonzero charges of a row
or input bit. The two extra coordinates enforce equality of the exponent
to the negative public index. The all-zero address contributes the index
exactly once. The selector is fixed throughout the simulation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale
open Codec
variable (s : Scale)

/-- Information supplied to a local tensor in addition to incident cables. -/
abbrev Header := s.pid × Bool × s.Pin

abbrev pidCodec : Codec s.pid := word _
abbrev pinCodec : Codec s.Pin := (fin _).prod bool
abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
end Scale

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

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
