module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set

variable {I J : Type}

public theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y

public theorem Distance.of_pull_eq {d : Distance J} {e : Distance I} {f : I → J}
    (h : d.pull f = e) (x y : I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
