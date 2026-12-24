module
public import RH.Tensor.Simulation.RingRoute

/-! Each station has three incident words. At position zero it reads
the input bit of the address. At every other position it reads zero.
All stations use the same public exponent index and selector. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
variable (s : Scale)

abbrev Header := Site s × Bool × s.Pin
abbrev Cables := Dir → Fin s.n → Bool
abbrev Invoc := Header s × Cables s

abbrev siteCodec : Codec (Site s) := s.pidCodec.prod (fin s.L)
abbrev headerCodec : Codec (Header s) := (siteCodec s).prod (bool.prod s.pinCodec)
abbrev cablesCodec : Codec (Cables s) := pi (fun _ => word _)
abbrev invocCodec : Codec (Invoc s) := (headerCodec s).prod (cablesCodec s)

def Paired (c : Site s → Cables s) : Prop :=
  ∀ v d j, c v d j = c (near s v d) (rev d) j.rev

abbrev Wiring := {c : Site s → Cables s // Paired s c}
abbrev Table := Site s → Bool → s.Pin → Cables s → ℤ

variable {s}

def input (x : s.Input) (v : Site s) : Bool := if v.2 = first s then x v.1 else false

def header (x : s.Input) (i : s.Pin) (v : Site s) : Header s := (v, input x v, i)

namespace Table
variable (F : Table s)

def run : Invoc s → ℤ
  | ((v, b, i), c) => F v b i c

structure Fast : Prop where
  bound (v b i c) : |F v b i c| ≤ 1
  digits : Digits 0 (invocCodec s).src (s.B (6*peak)) F.run

def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : Wiring s, ∏ v, F v (input x v) i (c.val v)

def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.1.val : ℤ)) * F.pinCounts x i

end Table

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
