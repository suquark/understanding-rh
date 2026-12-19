module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.Defs
public import RH.Coefficients.Bose.Press
public import RH.Coefficients.Bose.Shift
public import RH.Coefficients.Sectors.Law
public import RH.Digits.Labels.Mask
public import RH.Digits.Labels.Read
public import RH.Geometry.Reflection.Probes.Implementation
import RH.Bounds.PrimePowers.Readout.Change
import RH.Bounds.PrimePowers.Readout.Join
import RH.Bounds.PrimePowers.Readout.Read
import RH.Digits.Labels.Representation
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
import RH.Geometry.Reflection.Probes.Cover
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Geometry.Reflection.Probes.ComparisonSector
import RH.Geometry.Reflection.Probes.ComparisonTaper

/-!
# Finite comparisons for probes

Prove both comparison rules for a tariff giving upper bounds
on implementation rates. This is the vector version needed here of
`t:prules`, parts (3) and (4).
-/

/-! ## Comparing to finite read prices -/

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Bose

variable {R E κ ι : Type} [CommRing R]

/-- Span of a finite set carrying the value, plus implicit center. -/
private lemma read_span {X} (T : Bose R E X) {s : Finset Plane} {z : E → R}
    (h : ∀ v ∈ s, T.label.center.Has v z) :
    T.Read (Signal.C z) (Profile.span s).toPL := by
  classical
  let u := insert (0 : Plane) s
  let f (v : Plane) := Pair.pl ⟨v, 0⟩
  refine (Read.sup' (s := u) (Finset.insert_nonempty ..) (f := f) ?_).mono ?_
  · refine fun v hv => .tap (.has ?_)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun _ _ e => congrArg z (e.2 rfl)
    · exact h v hv
  · intro P
    rw [PL.sup'_apply]
    have hv (v) (hv : v ∈ u) := Finset.le_sup' (f := fun v => f v P) hv
    refine (Cell.support_hull_le s).mpr ⟨?_, ?_⟩
    · simpa only [f, Pair.pl_apply, Pair.mk_apply, inner_zero_left, add_zero, zero_add]
        using hv _ (Finset.mem_insert_self ..)
    · intro v hv'
      simpa only [f, Pair.pl_apply, Pair.mk_apply, add_zero, zero_add]
        using hv _ (Finset.mem_insert_of_mem hv')

/-- After a finite read we have, in particular, a Bose read of
each genuine component on that profile. -/
private lemma read_lane [Finite ι] [Nonempty ι] (V : View Plane E)
    (z : E → κ → R) (s : ι → Finset Plane) (k : κ) :
    (Bose.empty R (V.read z s)).Read
      (Signal.C ((fun e => z e k) ∘ Shares.base)) (Profile.mask s).toPL := by
  let := Fintype.ofFinite ι
  have e : (fun e => z e k) ∘ Shares.base =
      ∑ i, fun l : Shares ι z => l.part i k := by
    funext l
    rw [Function.comp_apply, ← l.sum_part, finsum_eq_sum_of_fintype,
      Finset.sum_apply, Finset.sum_apply]
  rw [e, map_sum]
  refine .sum fun i _ => (read_span _ ?_).mono (Profile.mask_le s i)
  intro v hv _ _ h
  exact congrFun (V.has_read_part z s i v hv h.1) k

end Bose

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Probe band filling a deficit; completion to exact copies -/

open Filter
open scoped RealInnerProductSpace Topology
