-- Modified for the v2 source cleanup. See NOTICE.
import RH.RampInteger
import RH.Analysis.Poles.BinaryEndCofinal

/-! Each sufficiently large scale supplies one rational dilation
for a growing block of consecutive coefficient degrees. -/
namespace RampSingleBand

theorem from_binary_tables : RiemannHypothesis := Disk.Binary.rh_of_integer checked

end RampSingleBand
