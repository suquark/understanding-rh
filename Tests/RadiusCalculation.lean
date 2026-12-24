import RH.Prices.WireGrid.First.ShiftOffer
import Lean.Compiler.IR
import Lean.Compiler.NoncomputableAttr

/-! Compute the reserve on a finite list of rational entries. Denominators
are cleared once on distinct entries. The sum uses every index, including
all repetitions. The number of finite prime rows is a separate input. -/
section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
namespace LongInput
variable {n : ℕ}

def radius (r : ℚ) (d m : ℕ) := ⌊r * ((d:ℚ)/m)⌋₊ + 1

theorem radius_room (r : ℚ) (d m : ℕ) : r * ((d:ℚ)/m) < radius r d m := by
  rw [radius,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _


def entryCost (v : Fin n → ℚ) : ℕ :=
  let D := (Finset.univ.image v).lcm Rat.den
  Nat.clog 2 (∑ i, (((D/(v i).den:ℕ):ℤ)*(v i).num).natAbs)

def printedRadius (r : ℚ) (m : ℕ) (v : Fin n → ℚ) : ℕ :=
  radius r (entryCost v) (m+1)

/-- A row records its own length. The rational tolerance e is supplied
after the exclusion argument. Each retained column contributes its
own cost, including columns with the same list of entries. -/
abbrev EntryRow := Σ n : ℕ, Fin n → ℚ

def tableRadius (r e : ℚ) (m : ℕ) (v : Fin n → EntryRow) : ℕ :=
  radius (r/e) (∑ i, entryCost (v i).2) (m+1)

noncomputable section
open scoped Classical
variable {K S : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

theorem entryCost_eq (x : Raw K S) (e : Fin n ≃ x.X) :
    entryCost (fun i => (Reserve.rational K).symm (x.val (e i))) = Reserve.cost x.obj := by
  let := Fintype.ofFinite x.X
  let f := (Reserve.rational K).symm
  have same : Finset.univ.image (fun i => f (x.val (e i))) =
      (Set.finite_range x.val).toFinset.image f := by
    ext z
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Set.Finite.mem_toFinset,Set.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨e i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨e.symm y,by rw [e.apply_symm_apply]⟩
  unfold entryCost
  rw [same]
  exact congrArg (Nat.clog 2) (e.sum_comp fun i => (Reserve.cleared x i).natAbs)

theorem printedRadius_eq (x : Raw K S) (e : Fin n ≃ x.X) (r : ℚ) :
    printedRadius r (Fintype.card (Row K)) (fun i => (Reserve.rational K).symm (x.val (e i))) =
      radius r (Reserve.cost x.obj) (Reserve.count K) := by
  rw [printedRadius,entryCost_eq]
  rfl

variable {E : Finset (Obj K S × ℝ)}

def chargeAt (r : ℚ) (z : Obj K S × ℝ) : ℝ :=
  ((r * ((Reserve.cost z.1:ℚ) / Reserve.count K):ℚ):ℝ)


/-- Number the long input bounds once. The computational data
contain no real sites, proof of nonzero entries or classical choices. -/
theorem tableRadius_eq (d : Fin n ≃ ↥E) (v : Fin n → EntryRow)
    (x : Fin n → Raw K S) (row : ∀ i, (x i).obj = (d i).val.1)
    (index : ∀ i, Fin (v i).1 ≃ (x i).X)
    (entries : ∀ i j, (v i).2 j = (Reserve.rational K).symm ((x i).val (index i j))) (r e : ℚ) :
    tableRadius r e (Fintype.card (Row K)) v =
      radius (r/e) (∑ z ∈ E, Reserve.cost z.1) (Reserve.count K) := by
  have each (i) : entryCost (v i).2 = Reserve.cost (d i).val.1 := by
    rw [funext (entries i),entryCost_eq, row i]
  have total : ∑ i, entryCost (v i).2 = ∑ z ∈ E, Reserve.cost z.1 := by
    rw [← Finset.sum_coe_sort E (fun z => Reserve.cost z.1)]
    exact Fintype.sum_equiv d _ _ each
  rw [tableRadius,total]
  rfl

/-- The one printed radius pays every old bound. A positive rational
strictly below the geometric tolerance suffices even for an empty list. -/
theorem tableRadius_pays (d : Fin n ≃ ↥E) (v : Fin n → EntryRow)
    (x : Fin n → Raw K S) (row : ∀ i, (x i).obj = (d i).val.1)
    (index : ∀ i, Fin (v i).1 ≃ (x i).X)
    (entries : ∀ i j, (v i).2 j = (Reserve.rational K).symm ((x i).val (index i j)))
    {r e : ℚ} (hr : 0 < r) (he : 0 < e) {ε : ℝ} (small : (e:ℝ) < ε) :
    let R := tableRadius r e (Fintype.card (Row K)) v
    0 < R ∧ ∀ z ∈ E, chargeAt r z < (R:ℝ)*ε := by
  rw [tableRadius_eq d v x row index entries]
  let D := ∑ z ∈ E, Reserve.cost z.1
  let m := Reserve.count K
  let R := radius (r/e) D m
  have positive : 0 < R := Nat.succ_pos _
  refine ⟨positive,fun z hz => ?_⟩
  have total : r*((D:ℚ)/m) < R*e := by
    rw [← div_lt_iff₀ he,← div_mul_eq_mul_div]
    exact radius_room _ _ _
  have one : Reserve.cost z.1 ≤ D :=
    Finset.single_le_sum (f:=fun a => Reserve.cost a.1) (fun _ _ => Nat.zero_le _) hz
  have gap := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr one) (Nat.cast_nonneg m)) hr.le) total
  refine lt_trans (Rat.cast_lt (K:=ℝ) |>.mpr gap) ?_
  rw [Rat.cast_mul,Rat.cast_natCast]
  exact mul_lt_mul_of_pos_left small (Nat.cast_pos.mpr positive)

-- Setting the row count to zero computes the full unnormalized reserve.
-- This is precisely the stronger price used in the finite ticket.
theorem sufficient {Q : Finset (Obj K Plane × ℚ)}
    (d : Fin n ≃ ↥Q) (v : Fin n → EntryRow)
    (x : Fin n → Raw K Plane) (row : ∀ i, (x i).obj = (d i).val.1)
    (index : ∀ i, Fin (v i).1 ≃ (x i).X)
    (entries : ∀ i j, (v i).2 j = (Reserve.rational K).symm ((x i).val (index i j)))
    {r θ : ℚ} (hr : 0 < r) (ht : 0 < θ) :
    let b := tableRadius r (θ/2) 0 v
    b = FiniteStock.Shifts.inputScale Q r θ ∧ 0 < b ∧
      ∀ q ∈ Q, r*(Reserve.cost q.1:ℚ) ≤ b*(θ/2) := by
  have each (i) : entryCost (v i).2 = Reserve.cost (d i).val.1 := by
    rw [funext (entries i),entryCost_eq,row i]
  have total : ∑ i, entryCost (v i).2 = ∑ z ∈ Q, Reserve.cost z.1 := by
    rw [← Finset.sum_coe_sort Q (fun z => Reserve.cost z.1)]
    exact Fintype.sum_equiv d _ _ each
  have same : tableRadius r (θ/2) 0 v = FiniteStock.Shifts.inputScale Q r θ := by
    rw [tableRadius,total,radius]
    simp only [zero_add,Nat.cast_one,div_one]
    rfl
  rw [same]
  exact ⟨rfl,FiniteStock.Shifts.choose_scale Q hr ht⟩

end
end LongInput
end
#print axioms LongInput.sufficient
#print axioms LongInput.printedRadius_eq
#print axioms LongInput.tableRadius_eq
#print axioms LongInput.tableRadius_pays

open LongInput Lean

/-! The term 2/3 is repeated. The common denominator is 15, the absolute
sums are 13 and 23, and the charges are 4 and 5 bits. -/
#guard entryCost ![(2/3:ℚ),-1/5] == 4
#guard entryCost ![(2/3:ℚ),-1/5,2/3] == 5
#guard printedRadius 4 1 ![(2/3:ℚ),-1/5] == 9
#guard printedRadius 4 1 ![(2/3:ℚ),-1/5,2/3] == 11
#guard printedRadius 4 0 ![(0:ℚ)] == 1

/-- The charges are 4 and 5. At r=4, e=1/2 and m+1=2,
the strict bound is (4+5)*8/2=36, so the radius is 37. -/
private def pairRows : Fin 2 → EntryRow :=
  ![⟨2, ![2/3,-1/5]⟩, ⟨3, ![2/3,-1/5,2/3]⟩]

#guard tableRadius 4 (1/2) 1 pairRows == 37
#guard tableRadius 4 (1/2) 0 pairRows == 73
#guard tableRadius 4 2 1 pairRows == 10
#guard tableRadius 4 1 1 (fun _ : Fin 2 => pairRows 0) == 17
#guard tableRadius 4 1 1 (fun _ : Fin 1 => pairRows 1) == 11
#guard tableRadius 4 (1/3) 1 (fun i : Fin 0 => Fin.elim0 i) == 1

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let allowed ← IO.FS.lines "inventory/externals.tsv"
  for start in [``LongInput.printedRadius, ``LongInput.tableRadius] do
    let mut todo := #[start]
    let mut seen : NameSet := {}
    let mut ext : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some d := IR.findEnvDecl env n | throwError "no IR declaration {n}"
      if d.getInfo.sorryDep?.isSome then throwError "invalid IR declaration {n}"
      if Lean.isNoncomputable env n || ["Classical","Real","Complex","Float","Float32"].any
          (n.toString.splitOn ".").contains then throwError "unavailable computation {n}"
      match d with
      | .extern .. =>
        unless allowed.contains n.toString do throwError "external not on the list of allowed externals {n}"
        ext := ext.insert n
      | _ => pure ()
      for dep in IR.collectUsedDecls env [d] do
        unless seen.contains dep do todo := todo.push dep
    for root in [``LongInput.radius,``LongInput.entryCost] do
      unless seen.contains root do throwError "missing executable dependency {root}"
    logInfo m!"{start} reaches {seen.size} IR declarations and {ext.size} listed externals."
