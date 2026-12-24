module
public import RH.Coefficients.Phase.NetCollect
public import RH.Coefficients.Net.BoxSwap
public import RH.Coefficients.Net.WeightedAppend
public import RH.Coefficients.Net.WayPrice
public import RH.Coefficients.Net.NetSoft
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}

structure Tables (G : Filter Ω) (R K L : Type) [CommRing R] [Field K] (p : ℕ) where
  D : LocalData R K p
  t : ℝ
  P : AbsoluteValue K ℝ
  H : AbsoluteValue K ℝ
  hs : D.Scalar t P H
  hot : Readout G R L
  cold : Readout G R L
  lh : Lower hot t
  fh : Free hot t
  lc : Lower cold t
  fc : Free cold t

variable {C : Tables G R K L p}

/-- X are the ordinary rows, with the positive copies stored at U.
The separate correction rows indexed by S are only added by table. -/
structure Board (C : Tables G R K L p) (S : Finset (Seed T p)) (X : Type) where
  W : Weighted C.D C.P C.t L X
  j : I → X
  U : S → X
  old : ∀ r, T.Embeds (W.atScale r) j
  free : ∀ i, W.ρ (j i) = 0
  pin : ∀ i, W.ρ (U i) = C.D.beta

namespace Board
variable (B : Board C S X)

def z (i : S) : Signal R L X := Signal.C i.val.x - Signal.var (B.U i)
def table (d b : ℝ) : Bose R L (X ⊕ S) :=
  Box.system (B.W.atScale d)
    (fun i : S => Score.shift (-b) (i.val.A.rescale p))
    (fun i : S => Score.shift (-b) (i.val.B.rescale p)) B.z

abbrev high := B.table 1 0
abbrev low := B.table 0 C.D.beta

def inc : I → X ⊕ S := Sum.inl ∘ B.j
def lift (x : Signal R L I) := Signal.rename B.j x

theorem in_table (d b : ℝ) : T.Embeds (B.table d b) B.inc :=
  (B.old d).trans ((embeds_addRows _ _).trans (embeds_addTaps _ _ _))

theorem zero_pay [Finite I] (x : Signal R L I) :
    payable C.D C.P C.t B.W.ρ 0 (B.lift x) :=
  (payable.zero_rows C.hs x).rename C.hs.ultra B.free

def shadow (x : Signal R L I) (q : Signal R L X) : Signal R L (X ⊕ S) :=
  Signal.rename B.inc x - Signal.rename Sum.inl q

structure Bound (x : Signal R L I) (q : Signal R L X) (a : ℝ) (f : PL) (e : ℝ) : Prop where
  charge : payable C.D C.P C.t B.W.ρ a q
  hot : Soft B.high (B.shadow x q) (f - PL.const e)
  cold : Soft B.low (B.shadow x q) (f - PL.const (e+a))

end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
