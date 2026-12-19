module
public import RH.Bounds.Pullback.PullLayout
public import RH.Prices.Places.Columns.OffsetColumns
public import RH.Prices.Places.Joint.WireBox
public import RH.Prices.Places.Sampling.JDebit
public import RH.Supplement.Tables.MeshCuts

/-! Complete the observations at their original positions. One rational
dilation moves all sites, so generate the entire column at once. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
open Certified.RationalRead.LocalBound.FiniteDemand
namespace ExactPrice.Pullback.Batch
open Offset.Columns Payments.WireSheet
variable {X : Type} (d : Data X) (z : X → ℤ) (s : Finset Nat.Primes) (n : ℕ)

def shape := cell (grouped d).labels (read (grouped d)) z

def jobs : List RationalRead.Job :=
  if h : integerTarget (shape d z) then
    (MeshCuts.placements (positionList (grouped d)) n).map fun q =>
      ⟨s,RawMove.relocate (shape d z) q,h⟩
  else []

variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K) [Finite X] [Nonempty X]
    {V : View Plane X} (h : Shows d.cols V) (sep : V.Separates)
    {T : X → K} (hz : ∀ x, T x = (z x : K)) (nz : T ≠ 0)

include h sep in
omit [Finite X] [Nonempty X] in
theorem position_injective :
    Function.Injective (position (grouped d).labels (read (grouped d))) := by
  intro x y e
  apply sep
  intro t
  apply (matched_at d h t x y).mp
  change (code (grouped d)).tag x = (code (grouped d)).tag y at e
  rw [e]

include h hz in
omit [NumberField K] in
theorem before :
    seen w (RawMove.relocate (shape d z) (positionList (grouped d))) =
      ticket V.layout (V.expand T) := by
  obtain ⟨e,he,ee⟩ := represented_at d h
  let a := grouped d
  let f := (code (grouped d)).tag
  have key : e ∘ f = V.encode := funext ee
  have exactRow : (shape d z).tensor w = (V.expand T) ∘ e := by
    refine (tensor a.labels (read a) z w hz).trans ?_
    change View.push f T = View.push V.encode T ∘ e
    rw [← key,← View.push_push,View.push_equiv,Function.comp_assoc,e.symm_comp_self,Function.comp_id]
  apply Raw.obj_eq.mpr
  exact .inl ⟨e,he,fun j => congrFun exactRow j⟩

include h sep hz nz in
omit [NumberField K] [Nonempty X] in
theorem valid_shape : integerTarget (shape d z) = true ∧
    squareMass (shape d z) = Charges.mass (V.expand z) := by
  have inj := position_injective d h sep
  have live : z ≠ 0 := by
    intro e
    exact nz (funext fun x => by rw [hz,e,Pi.zero_apply,Int.cast_zero,Pi.zero_apply])
  refine ⟨valid _ _ _ inj live, (mass_eq _ _ _ inj).trans ?_⟩
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite V.Space
  simp only [Charges.mass,finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective V.encode sep.injective _ _ ?_ ?_
  · intro k hk
    simp [V.expand_of_notMem _ hk]
  · intro x
    rw [sep.expand_encode]

include h sep hz nz in
omit [NumberField K] in
theorem emitted {a : ℝ} (ha : 0 ≤ a) (hn : a ≤ n) :
    ∃ j ∈ jobs d z s n, j.primes = s ∧
      seen w j.cell = Obj.map (stepTo n) (ticket (V.layout.map (a • ·)) (V.expand T)) ∧
      squareMass j.cell = Charges.mass (V.expand z) := by
  obtain ⟨ok,mass⟩ := valid_shape d z h sep hz nz
  let g := positionList (grouped d)
  let q := fun i => mesh n (a • Survey.site (g i))
  rw [jobs,dite_eq_left ok]
  refine ⟨⟨s,RawMove.relocate (shape d z) q,ok⟩,
    List.mem_map.mpr ⟨q,MeshCuts.contains g n ha hn,rfl⟩,rfl,?_,mass⟩
  change seen w (RawMove.relocate (shape d z) q) =
    Obj.map (stepTo n) (Obj.map (a • ·) (ticket V.layout (V.expand T)))
  rw [Obj.map_map]
  have hb := (RawMove.relocate_eq w (shape d z) g).symm.trans (before d z w h hz)
  refine (RawMove.relocate_eq w (shape d z) q).trans ?_
  rw [← hb, Obj.map_map]
  rfl

end ExactPrice.Pullback.Batch
end
