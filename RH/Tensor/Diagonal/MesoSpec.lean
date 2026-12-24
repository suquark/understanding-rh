module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorSpec
public import RH.Tensor.Grammar.DSL
public import RH.Tensor.Diagonal.Scale

/-! The single subdivision uses the original shrink factor and block size. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale

/-- Shrink goal. -/
abbrev mesoShrink (s : Scale) := s.B (2*gap)
/-- Block size cap. -/
abbrev mesoSize (s : Scale) := s.B (10^950)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
