import RH.Digits.Holdings.WeightHalfView
import RH.Digits.Correction.WeightBinaryReadTerms
import RH.Digits.Multiplicity.WeightPaid
import RH.Digits.Comparison.WeightTablePaidRows
import RH.Digits.Comparison.WeightHalfPaid
import Lean.Util.FoldConsts

/-! Independent check that the actual finite sets of physical tips are
unchanged when the same line formula is used for all row indices. -/
namespace UniformDigits.Weight.Half
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BinaryChoice (tips normal hi Geometry normalScale)
noncomputable section
variable {D : OneBox.Layout}

theorem tips_smul (L Z : ℝ) (v : Plane) {c : ℝ} (hc : 0 < c) :
    tips L Z (c • v) = tips L Z v := by
  have eq : normalScale (c • v) • (c • v) = normalScale v • v := by
    rw [smul_smul]
    simp only [normalScale,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hc,
      ←mul_max_of_nonneg _ _ hc.le,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
  unfold tips
  rw [eq]

section
open BinaryChoice
open OAI.NumberTheory.ExtendedRiemannHypothesis (axis)
variable {D : OneBox.Layout} (f : D.layout.Fan)

private theorem upper_direction :
    ∃ c : ℝ, 0 < c ∧ line f D.r = c • normal (hi f) := by
  have h := (by norm_num : (0:ℝ) < 1/2).trans_le D.frac_range.2.2
  let c := D.upperFrac⁻¹ * (f.b-f.a)⁻¹
  have hd := sub_pos.mpr f.bounds.gap
  have e : c * (hi f-f.a) = 1 := by
    rw [hi,Boxes.Layout.Fan.slope,add_sub_cancel_left]
    unfold c
    field_simp
  refine ⟨c,mul_pos (inv_pos.mpr h) (inv_pos.mpr hd),?_⟩
  rw [line,RowGrid.exact_end,smul_smul]
  ext j
  fin_cases j
  · simp [normal,axis,c] at *
    linarith only [e]
  simp [normal,axis,c]

end

private theorem move_smul (b : Bool) (c : ℝ) (v : Plane) :
    BinaryChoice.Order.move b (c • v) = c • BinaryChoice.Order.move b v := by
  ext i
  fin_cases i <;> cases b <;>
    simp [BinaryChoice.Order.move,BinaryChoice.vec,BinaryChoice.Order.turn]

theorem unchanged (G : Geometry D) (n : ℕ) :
    let v := BinaryChoice.Order.move G.forward
      (if n = D.r then normal (hi G.fan) else BinaryChoice.line G.fan n)
    below G n = tips (G.row n) D.layout.Z v ∧
      above G n = tips (G.row n) D.layout.Z (-v) := by
  unfold below above
  by_cases eq : n = D.r
  · subst n
    obtain ⟨c,hc,e⟩ := upper_direction G.fan
    simp only [ite_true,e,move_smul,← smul_neg,tips_smul _ _ _ hc,and_self]
  simp only [ite_eq_right eq,and_self]

#print axioms unchanged
end
end UniformDigits.Weight.Half

namespace UniformDigits.Weight.Program
variable (v : OneParameters.Input)

theorem gamma_early (hh : v.h = 1) : gamma v = 2 := by
  rw [gamma,ν_early v hh,pow_one]

theorem den_early (hh : v.h = 1) : den v = (2 : ℤ)^v.m := by
  rw [den,expo_early v hh]

end UniformDigits.Weight.Program

/-! The new residue represents exactly the original low bits, including
when the signed second piece is negative. -/
namespace UniformDigits.Weight.Program
open OnePolynomial
variable (v : Params) (w : OneCompute.Input)

theorem old_bits (i : ℕ) (h : v.h = 1) (hi : i < r v.m v.h) :
    q v w i % (2 * den v) = rowScale v i * (C v w i % (2:ℤ)^i) := by
  have eq : 2 * den v = rowScale v i * (2:ℤ)^i := by
    rw [rowScale,den_early v h,gamma_early v h, mul_assoc,←pow_add,
      Nat.sub_add_cancel hi.le,h,r_one]
  have pos : 0 < rowScale v i := by rw [rowScale,gamma_early v h]; positivity
  rw [q,eq]
  have small := mul_lt_mul_of_pos_left (Int.emod_lt_of_pos (C v w i)
    (show 0 < (2:ℤ)^i by positivity)) pos
  have same : rowScale v i * C v w i ≡ rowScale v i * (C v w i % (2:ℤ)^i)
      [ZMOD rowScale v i * (2:ℤ)^i] := by
    apply Int.modEq_iff_dvd.mpr
    rw [←mul_sub]
    exact mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp (Int.emod_emod _ _).symm)
  exact Eq.trans same (Int.emod_eq_of_lt
    (mul_nonneg pos.le (Int.emod_nonneg _ (by positivity))) small)

#print axioms old_bits
end UniformDigits.Weight.Program

/-! Local audit of the replacement. The first two tests isolate the
dependence of the final read on earlier residues. -/
namespace UniformDigits.Weight
open Program OnePolynomial Finset

theorem requested {v : Program.Params} {k i : ℕ}
    (hi : i < K v.m v.h ∨ i = r v.m v.h)
    (hk : k ∈ Ico 1 i) (nonzero : coefficient v i k ≠ 0) :
    k < K v.m v.h := by
  rcases hi with low|e
  · exact (mem_Ico.mp hk).2.trans low
  subst i
  by_cases short : v.h = 1
  · simpa only [short,r_one,K_one] using (mem_Ico.mp hk).2
  simp [coefficient,short] at nonzero

/-- On the long branch the two terminal readings use no earlier second piece. -/
theorem direct {I K : Type*} [Fintype I] {v : Program.Params}
    {H : PositiveRead.Rules K I (v.q : ℤ)} {g : OneHold.Plane H}
    {w : I → OneCompute.Input} {t : I → OneCompute.Fan}
    (u : Holds v g w t) (long : v.h = v.m)
    (aux : H.read (OneHold.binarySpeed g (OneLine.Scale.ofInput v))
      (fun i => ((w i).A : ℤ))) :
    H.read (OneHold.dest g) (fun i => Program.e v (w i) (t i) % (2 * den v)) := by
  have ne : v.h ≠ 1 := by rw [long]; exact (show 1 < v.m from v.q_two.trans v.q_le_m).ne'
  have hb : H.read (OneHold.target u.fan g)
      (fun i => Program.B v (w i) (r v.m v.h) % (2*den v)) := by
    simpa [Program.B,coefficient,ne] using H.const (OneHold.target u.fan g) 0
  have ord := (OneLine.Scale.ofInput v).D.frac_range.2.1
  have upper := u.end_sum aux hb ⟨ord,le_rfl⟩ u.upperG
  have lower := u.end_sum aux hb ⟨le_rfl,ord⟩ u.final
  have kept := H.localOp upper lower (fun a b => (a-b) % (2 * Program.den v))
  simp only [Int.emod_sub_emod,Int.sub_emod_emod,add_sub_add_right_eq_sub] at kept
  exact kept

/-- Two numerical inputs of the row calculation. They are not
asserted to satisfy the full geometric size assumptions. -/
example :
    (20 - 4 : ℤ) % 8 = 8 % 8 ∧ (4 - 9 - 8 : ℤ) % 8 = (-13 : ℤ) % 8 ∧
    (16 - 4 : ℤ) % 8 = 4 % 8 ∧ (4 - 7 - 4 : ℤ) % 8 = (-7 : ℤ) % 8 ∧
    (4 - 7 : ℤ) % 8 ≠ (-7 : ℤ) % 8 := by decide

#print axioms requested
#print axioms direct
#print axioms Read.terms
#print axioms Holds.strip_of_band
#print axioms Half.paid
#print axioms Half.unchanged

open Lean
set_option maxHeartbeats 1200000 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[``Read.terms]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing {n}"
    if n == `sorryAx then throwError "placeholder in {n}"
    let some m := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[m.toNat]!
    if modName == `WeightReadTransport then throwError "old transport: {n}"
    unless modName.toString.startsWith "RH.Digits." &&
        modName.toString.contains ".Weight" do continue
    if ci.isUnsafe || ci.isPartial then throwError "unsafe {n}"
    for d in ci.getUsedConstantsAsSet.toList do
      unless seen.contains d do todo := todo.push d
  let expected := [``Read.terms, ``Read.pair, ``Holds.read_residue, ``Holds.residues,
    ``Holds.end_sum, ``Holds.final_right, ``Holds.upperG, ``Holds.pieces, ``Holds.earlier, ``Read.row, ``Read.preceding,
    ``PositiveRead.Rules.residue, ``Parallel.holds, ``Parallel.destination, ``Program.rowScale,
    ``Program.coefficient, ``Program.weighted_row, ``Program.gain_delta,
    ``Program.program_read, ``Program.correction, ``Program.run, ``Parallel.side, ``Parallel.top]
  for n in expected do
    unless seen.contains n do throwError "unreached {n}"
  for n in [`UniformDigits.Weight.Program.modulus, `UniformDigits.Weight.Program.end_read,
      `UniformDigits.Weight.Program.early_row, `UniformDigits.Weight.Read.enough,
      `UniformDigits.Weight.Half.read, `UniformDigits.Weight.Half.last_line] do
    if seen.contains n then throwError "old modulus path {n}"
  logInfo m!"Required declarations reached from Read.terms: {expected.length}."
end UniformDigits.Weight
