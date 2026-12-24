import RH.RampWitness
import RH.Primes.Tests.BinaryEndInteger
import RH.Primes.Search.WideStop
import RH.Primes.Search.WideBand
import Lean.Compiler.IR

open Lean
namespace Disk.Binary.Runtime
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  unless allowed[0]? == some "name" do throwError "bad external inventory"
  let integer := [``checkScale, ``checkLong, ``checkShift, ``shifts, ``C₀, ``extra, ``marks,
    ``passAt, ``rationalPrimes, ``endpoint, ``period, ``growth, ``belowPow,
    ``cutMarks, ``gaps, ``failed, ``failedRatio]
  let witness := [``requestedJ, ``requestedA, ``explicitPower, ``explicitX, ``explicitAnswers,
    ``binCount, ``binWitness, ``binFailures, ``binAnswers, ``probePoints, ``firstTrue, ``firstWitness]
  let wide := [``RampWindow.Wide.M, ``RampWindow.Wide.offset, ``RampWindow.Wide.left,
    ``RampWindow.Wide.unit, ``RampWindow.Wide.depth, ``RampWindow.Wide.right, ``RampWindow.Wide.block,
    ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.checkCell, ``RampWindow.Wide.row,
    ``RampWindow.Wide.scan, ``RampWindow.Wide.test, ``RampWindow.Wide.spacing]
  let window := [``Intervals.start, ``Intervals.gridPair, ``Intervals.gridTable,
    ``RampWindow.Wide.gapTable, ``b, ``m, ``X, ``C, ``U] ++ wide
  let roots := integer ++ window
  let retired := [`RampWindow.Blocks, `RampBand.firstFrom, `RampWindow.limit, `RampWindow.keptTable,
    `RampWindow.centerTable, `RampWindow.gapTable, `RampWindow.M, `RampWindow.count,
    `RampWindow.ratio, `RampWindow.origin, `RampWindow.edge, `RampWindow.row, `RampWindow.accepts,
    `RampWindow.test, `RampWindow.spacing,
    `RampWindow.Wide.between, `RampWindow.Wide.Valid, `RampWindow.Wide.Passed, `RampWindow.Wide.Net,
    `RampWindow.Wide.partialProduct, `RampWindow.Wide.bits, `RampWindow.Wide.rounded,
    `RampWindow.Wide.walk, `RampWindow.Wide.advance, `RampWindow.Wide.price,
    `RampWindow.Wide.room, `RampWindow.Wide.State, `RampWindow.Wide.span,
    `TentTable, `RampWindow.Wide.Runtime, `RampWindow.Tests, `Disk.Binary.GapRuntime,
    `Disk.Binary.Intervals.inside, `Disk.Binary.Intervals.kept,
    `Disk.Binary.Intervals.initialTable, `RampSingleBand.spacing, `RampSingleBand.scan, `RampSingleBand.test,
    `Disk.Binary.Sensor.accepts, `Disk.Binary.Sensor.sampleTest,
    `Disk.Binary.Sensor.fixedQ, `Disk.Binary.Sensor.scaleQ,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.limit,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.marks,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.nextMid,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.samples,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.ratio,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart.hits,
    `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ShiftTable.candidates,
    `UniformDigits.BinaryPeriod, `UniformDigits.OnePeriod.largest,
    `UniformDigits.OnePeriod.first, `UniformDigits.OnePeriod.trial,
    `UniformDigits.OnePeriod.answer, `UniformDigits.OnePeriod.decode,
    `UniformDigits.Weight.Program.base, `UniformDigits.Weight.Program.last,
    `UniformDigits.OneCompute.build, `UniformDigits.OneCompute.four,
    `UniformDigits.OneCompute.full,
    `UniformDigits.OneCompute.run,
    `UniformDigits.OneCompute.zPair,
    `UniformDigits.TapeCompute.build, `UniformDigits.TapeCompute.supplied,
    `UniformDigits.Tape.Program, `UniformDigits.TapeInverse.rows, `UniformDigits.Tape.Raw.high,
    `UniformDigits.Tape.Budget, `UniformDigits.Tape.output, `UniformDigits.BinaryCompute.banks,
    `UniformDigits.BinaryCompute.rawTerms, `UniformDigits.BinaryCompute.rawZero,
    `UniformDigits.BinaryCompute.family, `UniformDigits.BinaryCompute.position,
    `UniformDigits.BinaryCompute.zeroLocal, `UniformDigits.BinaryCompute.assignment,
    `UniformDigits.BinaryCompute.program, `UniformDigits.BinaryCompute.enumerate,
    `UniformDigits.BinaryCompute.Family, `UniformDigits.BinaryCompute.Position,
    `UniformDigits.BinaryCompute.Local, `UniformDigits.BinaryCompute.Assignments,
    `UniformDigits.word, `UniformDigits.digit, `UniformDigits.recover,
    `Disk.Binary.firstExponent, `Disk.Binary.trial, `Disk.Binary.requestedExponent,
    `Disk.Binary.requestedX, `Disk.Binary.requestedAnswers, `Disk.Binary.report,
    `RampBand.spacing, `RampBand.test, `RampBand.scan, `RampBand.stripQ,
    `Disk.Binary.Sensor.movingQ, `Disk.Binary.Sensor.spaceQ]
  let mut union : NameSet := {}
  let mut used : NameSet := {}
  -- Check each phase separately. The search on J,t cannot see shifts or gaps.
  let search := [``RampWindow.Wide.spacing]
  let trial := [``RampWindow.Wide.test]
  let cellLoop := [``RampWindow.Wide.scan]
  let cellOps := [``RampWindow.Wide.row, ``RampWindow.Wide.checkCell,
    ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.block]
  let bounds := [``RampWindow.Wide.M, ``RampWindow.Wide.offset,
    ``RampWindow.Wide.unit, ``RampWindow.Wide.depth]
  let marksAt := [``marks, ``passAt, ``rationalPrimes, ``endpoint]
  let exact := [``cutMarks, ``gaps, ``failed, ``failedRatio]
  let scales := [``checkScale, ``checkLong, ``checkShift, ``shifts]
  let translated := [``Intervals.gridPair, ``Intervals.gridTable]
  let gapList := [``RampWindow.Wide.gapTable]
  let shifted := marksAt ++ exact ++ scales ++ witness ++ translated ++ gapList
  let certificate := [``checkScale]
  let fullLoop := [``checkLong]
  for group in [witness,cellLoop,trial,search,wide,gapList,fullLoop,certificate,roots] do
    let mut seen : NameSet := {}
    let mut todo : Array (Name × Name) := #[]
    for root in group do
      if seen.contains root then throwError "repeated root {root}"
      let some d := IR.findEnvDecl env root | throwError "no IR for {root}"
      let inputs := d.params.map (·.ty)
      let data := (inputs.filter (· != .erased)).size
      if [``RampWindow.Wide.spacing, ``RampWindow.Wide.offset, ``RampWindow.Wide.M,
          ``RampWindow.Wide.depth, ``RampWindow.Wide.primeProduct, ``RampWindow.Wide.block].contains root &&
          (inputs.size != 2 || data != 2) then
        throwError "unexpected search or grid parameter arguments for {root}: {repr inputs}"
      if [``RampWindow.Wide.test, ``RampWindow.Wide.left, ``RampWindow.Wide.right,
          ``RampWindow.Wide.unit, ``RampWindow.Wide.checkCell, ``RampWindow.Wide.row].contains root &&
          (inputs.size != 3 || data != 3) then
        throwError "unexpected interval arguments for {root}: {repr inputs}"
      if root == ``RampWindow.Wide.scan && (inputs.size != 4 || data != 4) then
        throwError "unexpected grid arguments for {root}: {repr inputs}"
      if root == ``gaps && (inputs.size != 1 || data != 1) then
        throwError "unexpected gap arguments for {root}: {repr inputs}"
      if [``cutMarks, ``failed, ``failedRatio, ``RampWindow.Wide.gapTable].contains root &&
          (inputs.size != 3 || data != 3) then
        throwError "unexpected exact scan or table arguments for {root}: {repr inputs}"
      if root == ``endpoint && (inputs.size != 5 || data != 5) then
        throwError "unexpected endpoint arguments for {root}: {repr inputs}"
      if [``checkScale, ``checkLong, ``belowPow].contains root && (inputs.size != 2 || data != 2) then
        throwError "unexpected scale arguments for {root}: {repr inputs}"
      if [``checkShift, ``marks, ``probePoints].contains root && (inputs.size != 3 || data != 3) then
        throwError "unexpected scan arguments for {root}: {repr inputs}"
      if [``shifts, ``passAt, ``rationalPrimes].contains root && (inputs.size != 4 || data != 4) then
        throwError "unexpected prime test arguments for {root}: {repr inputs}"
      if root == ``firstWitness && (inputs.size != 5 || data != 5) then
        throwError "unexpected witness arguments for {root}: {repr inputs}"
      todo := todo.push (root,root)
      seen := seen.insert root
    let mut next := 0
    while next < todo.size do
      let (n,root) := todo[next]!
      next := next + 1
      union := union.insert n
      if (`Classical).isPrefixOf n || (`Real).isPrefixOf n then
        throwError "non-numerical call in {root}: {n}"
      if retired.any (·.isPrefixOf n) then
        throwError "retired program called from {root}: {n}"
      if [cellLoop,trial,search,wide].contains group && shifted.any (·.isPrefixOf n) then
        throwError "the common search has a shift-dependent call in {root}: {n}"
      if group == cellLoop && (trial ++ search ++ bounds).any (·.isPrefixOf n) then
        throwError "a single cell scan calls the parameter search: {n}"
      if group == trial && search.any (·.isPrefixOf n) then
        throwError "the fixed-H test restarts its own search: {n}"
      if group == gapList && (scales ++ witness ++ wide ++ translated).any (·.isPrefixOf n) then
        throwError "normalizing the failed gaps calls a cell scan, spacing or witness program: {n}"
      if group == fullLoop && (``checkScale).isPrefixOf n then
        throwError "enumeration calls the scale test in {root}: {n}"
      if (group == fullLoop || group == certificate) && (witness ++ wide ++ gapList ++ translated).any (·.isPrefixOf n) then
        throwError "certificate calls a witness or spacing function in {root}: {n}"
      if witness.contains root && (scales ++ exact ++ wide ++ gapList ++ translated).any (·.isPrefixOf n) then
        throwError "witness calls a global scan, table or spacing program in {root}: {n}"
      let some d := IR.findEnvDecl env n | throwError "no IR in {root}: {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid IR dependency in {root}: {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "unlisted external in {root}: {n}"
        used := used.insert n
      | _ => _root_.Pure.pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do
          seen := seen.insert dep
          todo := todo.push (dep,root)
    let shared := marksAt ++ [``period, ``growth]
    let gapsUsed := shared ++ [``cutMarks, ``gaps, ``failed]
    let required :=
      if group == cellLoop then cellOps
      else if group == trial then bounds ++ cellLoop ++ cellOps
      else if group == search then trial ++ bounds ++ cellLoop ++ cellOps
      else if group == gapList then gapsUsed
      else if group == certificate then fullLoop
      else if group == fullLoop then gapsUsed ++ [``failedRatio, ``belowPow,
        ``checkShift, ``shifts]
      else if group == witness then shared ++ [``probePoints, ``firstTrue, ``firstWitness]
      else []
    for dep in required do
      unless seen.contains dep do throwError "missing call to {dep} from {group}"
    logInfo m!"{group.length} roots reach {seen.size} IR declarations"
  logInfo m!"{witness.length + roots.length} roots reach {union.size} distinct IR declarations including {used.size} listed externals"
end Disk.Binary.Runtime
