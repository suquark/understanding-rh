import Supplement.Matrix.MatrixFromEntries
import Supplement.Matrix.MatrixSchedule
import Examples.MatrixExample
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms
import Lean.Compiler.IR

open Lean OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open OAI.NumberTheory.Transcendence Tensor

set_option maxHeartbeats 18000000 in
run_cmd do
  let env ← getEnv
  -- An example cannot import the arithmetic endpoint or either of
  -- its consumers, even if that import leaves no proof-body edge.
  let endings := #[`RH.RampMainSingle, `RH.RampInteger, `RH.RampWitness,
    `RH.Analysis.Poles.BinaryEndCofinal, `RH.Primes.Tests.WholeEnd]
  for m in endings do
    if env.header.moduleNames.contains m then throwError "unexpected endpoint import {m}"
  let proofs := #[``Reduction.diagonal_eq,``Reduction.forward,``Reduction.backward,``Reduction.positive_entries,``Reduction.from_entries,
    ``word_price,``multiply,``flat,``selected,``padded,``block_sum,``MatrixWords.compare,
    ``weights,``num_groups,``bounds,``power_bound,``error_fee,``approx_of_length,``approx,``collapsed,``unsnap,
    ``int_rate,``rational_diagonal,``rational_point,``phi_eq,``realize_extra,``closed_interval,
    ``diagonal,``point,``transformed,``same_price,``matrix_price,``matrix_point,``available,``batch,
    ``Schedule.adic_eq,``Schedule.score_eq,``Schedule.labels_eq,``Schedule.members_eq,
    ``Schedule.price_of_length,``at_zero,``slope_det,``rank_of_form,``rank_limit,
    ``Example.det,``Example.all_primes,``Example.values,``Example.separated]
  for n in proofs do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let ax ← Lean.collectAxioms n
    unless ax.all (#[`propext,`Classical.choice,`Quot.sound].contains ·) do
      throwError "unexpected axiom at {n} = {ax}"
  logInfo m!"{proofs.size} proof roots use only permitted axioms"
  for (root, required) in #[
      (``Reduction.from_entries, #[``batch,``Reduction.diagonal_eq,``Reduction.positive_entries,
        ``Reduction.forward,``Reduction.backward,``Reduction.step,``Reduction.isolate,``Reduction.process]),
      (``batch, #[``word_price,``selected,``padded,``block_sum,``Family.pure_bound,
        ``OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount.all_words,``OAI.NumberTheory.ExtendedRiemannHypothesis.WeightedCount.weighted_groups,``Ground.combine,
        ``Family.binary_tax,``powerCap_bound,``unsnap,``ExactPrice.Test.finds,``available,
        ``transformed,``rational_point,``rational_diagonal]),
      (``Schedule.price_of_length, #[``approx_of_length,``Schedule.enough,``Schedule.adic_eq,
        ``Schedule.length,``powerCap,``word_price,``padded]),
      (``Example.separated, #[``matrix_price,``Example.values,``Example.forward,``Example.back])] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == `sorryAx || n == `RiemannHypothesis then throwError "forbidden dependency {n}"
      let some c := env.find? n | throwError "unresolved dependency {n}"
      if let some i := env.getModuleIdxFor? n then
        let source := env.header.moduleNames[i.toNat]!
        if endings.contains source || ["RH.Theorem","RH.IntegerTest","RH.Analysis.FromIntegerTest"].any
          (fun p => source.toString.startsWith p) then throwError "unexpected module {source}"
        unless ["RH.","Supplement.Matrix.","Examples.MatrixExample"].any (fun p => source.toString.startsWith p) do
          continue
      if c.isPartial || c.isUnsafe then throwError "non-total dependency {n}"
      for u in c.getUsedConstantsAsSet.toList do
        unless seen.contains u do todo := todo.push u
    for d in required do
      unless seen.contains d do throwError "missing live dependency of {root}: {d}"
    logInfo m!"{root} reaches {required.size} required declarations"
  let roots := #[``Reduction.compute,``Reduction.entries,``Schedule.adic,``Schedule.upper,``Schedule.budget,``Schedule.cap,``Schedule.length,
    ``Schedule.score,``Schedule.labels,``Schedule.members]
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  let mut used : NameSet := {}
  let mut visited : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    if [`Classical,`Real].any (·.isPrefixOf n) then throwError "forbidden IR dependency {n}"
    let some decl := IR.findEnvDecl env n | throwError "missing IR {n}"
    if decl.getInfo.sorryDep?.isSome then throwError "placeholder in {n}"
    match decl with
    | .extern .. =>
      unless allowed.contains n.toString do throwError "unlisted external {n}"
      used := used.insert n
    | _ => pure ()
    for dep in IR.collectUsedDecls env [decl] do
      unless visited.contains dep do todo := todo.push dep
  logInfo m!"{roots.size} numerical roots, {visited.size} IR declarations, {used.size} approved externals"

#print axioms batch
#print axioms Schedule.price_of_length
#print axioms slope_det
#print axioms rank_limit
#print axioms Example.separated
#check batch
#check Schedule.price_of_length

example : Schedule.adic 2 24 = 3 ∧ Schedule.adic 3 24 = 1 := by decide +kernel
example : Schedule.labels 2 Example.v 2 = {0,1,2,3,4,6} := by decide +kernel
example : (Schedule.members 2 Example.v 2 3).card = 2 := by decide +kernel

/- These examples run the program. Its correctness for every size and
input is established by the two transformation identities above. -/
run_cmd do
  let matrices : List (Reduction.Sq 3 × List ℕ) := [
    (!![1,5,25; 1,7,49; 1,11,121],[1,2,24]),
    (!![0,0,1; 0,1,2; -5,13,7],[1,1,5]),
    (!![0,1,2; 0,2,4; 0,0,0],[1,0,0])]
  for (A,expected) in matrices do
    let m := Reduction.compute A
    unless List.ofFn (Reduction.entries A) == expected do throwError "diagonal test"
    unless m.left * A * m.right == m.now && m.undoL * m.now * m.undoR == A do
      throwError "change of basis test"
  for a in [-2,-1,0,1,2] do
    for b in [-2,-1,0,1,2] do
      for c in [-2,-1,0,1,2] do
        for d in [-2,-1,0,1,2] do
          let A : Reduction.Sq 2 := !![a,b;c,d]
          let m := Reduction.compute A
          unless m.left * A * m.right == m.now && m.undoL * m.now * m.undoR == A do
            throwError "inverse test at {a},{b},{c},{d}"
          unless m.now 0 1 == 0 && m.now 1 0 == 0 && m.now 0 0 >= 0 && m.now 1 1 >= 0 do
            throwError "diagonal test at {a},{b},{c},{d}"
  logInfo "628 integer matrices checked in both directions"
