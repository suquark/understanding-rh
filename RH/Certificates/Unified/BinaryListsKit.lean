import RH.Bounds.PrimePowers.Sector.SectorActual
import RH.Bounds.Assembly.DirectCollect
import RH.Certificates.Detection.RationalDetector

/-! Instantiate the joint tests for the rational field and the single residue 2. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Thermal.Witness

namespace Disk.Binary.Lists

local instance nf : NumberField rationals := NumberField.of_ringEquiv ℚ rationals identify
local instance pb : PrimeBase rationals := PrimeBase.of_equiv identify

abbrev ordinaryKit := ShortFit.allowedKit rationals
abbrev inclusion := ints identify.toRingHom
abbrev modTwo : 𝓞 ℚ →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp Rat.integerIndex.toRingHom
abbrev observations := pairedAt ordinaryKit identify inclusion modTwo

theorem inhabited : NeBot (plus ordinaryKit) :=
  ExactPrice.RationalOnly.populated identify stock.1 stock.2

end Disk.Binary.Lists
