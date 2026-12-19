module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Pages.Pages

/-!
# Controlled vectors

Statement of the lower bound needed from ERH manuscript Lemma `t:capacity`, working
(in bits) on the spectral price on one page.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

/-- Control label `c` copied to all sites of `S`, and the vector `v c` at `tip`. -/
def controlled (S : Finset Plane) {m d : Type} [Fintype m] [Finite d]
    (v : m → d → K) : Obj K Plane :=
  (Raw.of ((Layout.shared (Subtype.val : S → Plane) m).prod (Layout.atom tip d))
    (fun z => ∑ c, if z.1 = (fun _ => c) then v c z.2 else 0)).obj

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
