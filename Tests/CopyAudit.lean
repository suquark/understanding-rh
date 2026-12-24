import Supplement.Copy.Output
import Supplement.Copy.Batch
import Mathlib.Tactic.FinCases
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace CopyExample
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line LineCriterion
open scoped Classical RealInnerProductSpace

private abbrev E := ZMod 8 × ZMod 8
private def first : E →+ ZMod 8 := ⟨⟨Prod.fst,rfl⟩,fun _ _ => rfl⟩
private def second : E →+ ZMod 8 := ⟨⟨Prod.snd,rfl⟩,fun _ _ => rfl⟩
private def sites : Fin 4 → Plane :=
  ![!₂[1,-1],!₂[0,1],!₂[1,1],!₂[2,-1]]
private def records : Fin 4 → E →+ ZMod 8 :=
  ![first+second,first+second,first,second]
private def ask (x : E) : Prop := x.1+x.2 = 0
private def dest : Plane := !₂[1,0]

private lemma pair (x y : E) (diff : ask x ≠ ask y) :
    dest ∈ convexHull ℝ (insert 0 (sites '' {i | records i x ≠ records i y})) := by
  have dn : x.1+x.2 ≠ y.1+y.2 := fun e => diff (congrArg (· = 0) e)
  have mid (i j : Fin 4) (hi : records i x ≠ records i y) (hj : records j x ≠ records j y)
      (eq : (1/2:ℝ) • sites i + (1/2:ℝ) • sites j = dest) :
      dest ∈ convexHull ℝ (insert 0 (sites '' {i | records i x ≠ records i y})) := by
    let S : Set Plane := insert 0 (sites '' {i | records i x ≠ records i y})
    have incl (l : Fin 4) (h : records l x ≠ records l y) : sites l ∈ S :=
      Set.mem_insert_of_mem _ ⟨l,h,rfl⟩
    rw [←eq]
    exact convex_convexHull ℝ S (subset_convexHull ℝ _ (incl i hi))
      (subset_convexHull ℝ _ (incl j hj)) (by norm_num) (by norm_num) (by norm_num)
  by_cases e : x.1 = y.1
  · have ne : x.2 ≠ y.2 := fun h => dn (congrArg₂ (·+·) e h)
    apply mid 1 3 dn ne
    ext j
    fin_cases j <;> norm_num [sites,dest]
  · apply mid 0 2 dn e
    ext j
    fin_cases j <;> norm_num [sites,dest]

example {Ω : Type*} {μ : Filter Ω} [μ.NeBot] {k : Type} [Field k] (J : Ice μ k) :
    Known J (table sites records) dest ask := by
  exact (copy_criterion (p:=sites) (f:=records) (z:=ask) (d:=dest) J).mpr pair E id

end CopyExample

open Lean

/-! Check the proof and type dependency closures of the two investigations.
Only the comparison of prices needs the word bound. Neither needs the RH conclusion. -/
private def reach (env : Environment) (root : Name) (full : Bool) : CoreM NameSet := do
  let mut seen : NameSet := {}
  let mut found : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n == `sorryAx then throwError "unproved step under {root}"
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`RH).isPrefixOf m || (`Supplement.Copy).isPrefixOf m do continue
    let some c := env.find? n | throwError "unknown declaration {n}"
    if c.isUnsafe || c.isPartial then throwError "unsafe or partial dependency {n}"
    let key := privateToUserName n
    found := found.insert key
    if key.components.contains `RampSingleBand then throwError "depends on the final proof at {key}"
    let value := c.value? (allowOpaque := true)
    match c with
    | .thmInfo _ | .opaqueInfo _ | .defnInfo _ =>
      if value.isNone then throwError "missing body of {n}"
    | .axiomInfo _ => throwError "project axiom {n}"
    | _ => pure ()
    let refs := if full then c.getUsedConstantsAsSet else
      (value.map Expr.getUsedConstantsAsSet).getD {}
    for k in refs do
      unless seen.contains k do todo := todo.push k
  return found

private def verify (root : Name) (required : List Name) (blocked : List Name := [])
    (types : List Name := []) : CoreM Unit := do
  let env ← getEnv
  let some info := env.find? root | throwError "unknown root {root}"
  if (info.value? (allowOpaque := true)).isNone then throwError "missing body {root}"
  let proof ← reach env root false
  let all ← reach env root true
  for n in required do
    unless proof.contains n do logError m!"missing proof path {root} to {n}"
  for n in types do
    unless info.type.getUsedConstantsAsSet.contains n do
      logError m!"missing explicit type dependency {root} to {n}"
  for n in blocked do
    if all.contains n then logError m!"premature dependency {root} to {n}"
  for a in ← Lean.collectAxioms root do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected axiom {a} at {root}"
  logInfo m!"{root} checked {proof.size} with bodies alone, {all.size} including types, {required.length} required proof links, {types.length} interface checks and {blocked.length} exclusions"

set_option maxHeartbeats 130000000 in
run_meta do
  let channel := [``UniformDigits.Line.onLine, ``UniformDigits.Line.sweep,
    ``LineCriterion.enter_injective, ``LineCriterion.by_sum]
  let price := [``UniformDigits.OnePeriod.gain]
  verify ``LineCriterion.free_of_test channel price
  verify ``LineCriterion.iff_hull ([``LineCriterion.witness, ``LineCriterion.width_strict] ++ channel) price
  verify ``LineCriterion.arbitrary_output [``LineCriterion.iff_hull, ``LineCriterion.orbit_free] price
  verify ``LineCriterion.witness [``LineCriterion.width_strict] price
  verify ``LineCriterion.copy_criterion [``LineCriterion.arbitrary_output, ``LineCriterion.along_map] price
  verify ``Permuted.identical_cuts [``Permuted.perm_of_fibres,``Permuted.matching_matrix, ``Permuted.row_matching,
    ``Permuted.compress, ``Permuted.subset_collision, ``Permuted.reduce] price
  verify ``Permuted.separation ([``Permuted.identical_cuts, ``Permuted.thin,
    ``Permuted.extra, ``Permuted.alternative, ``Permuted.cheap_budget] ++ price)
  verify ``Permuted.at_ten [``Permuted.separation]

  verify ``Permuted.compress_many [``Permuted.dictionary] price
  verify ``Permuted.many_words ([``Permuted.matching_of_counts,``Permuted.transcript_counts,
    ``Permuted.single_of_agrees,``Permuted.alternative,``Permuted.compress_many,
    ``Permuted.dictionary] ++ price)
  verify ``Permuted.large_batch [``Permuted.identifies] price [``Permuted.Agrees]
  verify ``Permuted.transcript_counts [] price [``Permuted.Agrees,``Permuted.Response]

  verify ``Permuted.forced_bijection [``Permuted.large_batch,``Permuted.counts_of_transcripts] price [``Permuted.SameTranscripts]
  logInfo "Copy and permutation tests passed"

#print axioms LineCriterion.copy_criterion
#print axioms Permuted.separation
#print axioms Permuted.at_ten
#print axioms Permuted.many_words
#print axioms Permuted.large_batch
#print axioms Permuted.transcript_counts
