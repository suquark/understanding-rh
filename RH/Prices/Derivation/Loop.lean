module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.OpenData
public import RH.Prices.Derivation.IntPanel
public import RH.Prices.Height.Defect
public import RH.Prices.Supply.Refusal
public import RH.Prices.Derivation.Final
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open TensorHeight.Checked Cube
open scoped Classical

namespace Certified
open FiniteInput

/-- The target cannot cost more than the joint product. Each possible
integer charge belongs to a finite interval fixed by the certified threshold. -/
def LowerTest.count {K I : Type} [Field K] [Fintype I] (m : LowerTest K I) :=
  ⌈m.value + 1/32⌉₊

/-- The supply data fix the target and every charged row. Only the auxiliary
tensor and its factorization with the target need to be specified separately. -/
structure Query (K I S X : Type) [Field K] [NumberField K] [Rows K] [Fintype I]
    [Finite S] [Fintype X] where
  m : LowerTest K I
  k : S → I
  L : Layout S X
  z : X → K
  hn : (Raw.of L z).obj ≠ 0
  hz : IntegralEntries z
  Y : Obj K I
  same : m.T = Obj.map k (Raw.of L z).obj * Y
  j : ℕ
  u : Places K → ℤ
  hu : ledger u ≤ 0
  r : ℚ
  hr : 0 ≤ r
  M : ℕ
  N : ℕ
  e : Row K → X → K
  split : Clears u M N z e

namespace Query
variable {K I S X : Type} [Field K] [NumberField K] [Rows K] [Fintype I]
  [Finite S] [Fintype X] (a : Query K I S X)

abbrev T := Obj.map a.k (Raw.of a.L a.z).obj
def radius := IntPanel.radial a.m.u (Set.finite_range a.k).toFinset
def fees := (quotes a.L a.z (errors a.z a.e) a.j a.r a.M a.N).image
  fun w => (Obj.map a.k w.1,w.2-a.radius)
def v := GridApprox.position ∘ a.m.u
def η := (a.m.δ:ℝ)
lemma pos : 0 < a.η := by unfold η;exact_mod_cast a.m.pos
def y := a.m.value + 3/64 - (a.j:ℚ)
/-- The list of tests and the charge are fixed before proving the
finite estimate. No nonempty space of simultaneous prices is required. -/
def shape : Cube.Checked.HeldCase K I :=
  ⟨a.j,Nat.cast_nonneg _,a.y,a.v,a.T,a.fees,a.Y,Finset.univ,a.η,a.pos⟩

lemma real_fees :
    a.shape.Q = (quotes a.L a.z (errors a.z a.e) a.j (a.r:ℝ) a.M a.N).image
      (fun w => (Obj.map a.k w.1,w.2-(a.radius:ℝ))) := by
  simp only [Cube.Checked.HeldCase.Q,shape,fees,quotes,Finset.image_insert,
    Finset.image_image,Function.comp_def,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat]

end Query
end Certified
