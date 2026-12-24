module
public import RH.Prices.WireGrid.Average.CubeBinary

/-! If s has period 2^b, the displacements used in order are
s^(2^(b-1)), …, s², s. Each new direction preserves the equalities
for those already used. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.CubeMean
variable {K I Y G E : Type} [Field K] [CommGroup G] [Fintype G]
  [Fintype I] [Fintype Y] {A : Rows K I} {u : Y → G → I} {B : Rows K (Sites I Y G)}

theorem bisect (z : State A u B) (s : G) (b : ℕ) (period : Tied B (s^(2^b))) :
    ∃ C, State A u C ∧ (∀ t, Tied B t → Tied C t) ∧ Tied C s := by
  induction b generalizing B with
  | zero => exact ⟨B,z,fun _ h => h,by simpa using period⟩
  | succ b ih =>
    rw [pow_succ,pow_mul,sq] at period
    obtain ⟨C,h,keep,hit⟩ := halve z period
    obtain ⟨D,w,next,done⟩ := ih h hit
    exact ⟨D,w,fun t p => next t (keep t p),done⟩

theorem insertDirections (A : Rows K I) (u : Y → G → I)
    (s : E → G) (b : ℕ) (period : ∀ e, s e ^ (2^b) = 1) (L : List E) :
    ∃ B, State A u B ∧ ∀ e ∈ L, Tied B (s e) := by
  induction L with
  | nil =>
    obtain ⟨B,z⟩ := start A u
    exact ⟨B,z,by simp⟩
  | cons e L ih =>
    obtain ⟨B,z,passed⟩ := ih
    obtain ⟨C,h,keep,hit⟩ := bisect z (s e) b (by rw [period]; exact tied_one)
    refine ⟨C,h,fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl|hf
    · exact hit
    · exact keep _ (passed f hf)

theorem binary [Fintype E] (A : Rows K I) (u : Y → G → I)
    (s : E → G) (b : ℕ) (period : ∀ e, s e ^ (2^b) = 1)
    (span : ∀ g : G, ∃ k : E → ℕ, (∏ e, s e ^ k e) = g) :
    ∃ B : Rows K (I ⊕ Y), Settled B.rows id ∧ Preserves A.rows Sum.inl B.rows ∧ Shifts B u := by
  obtain ⟨C,z,passed⟩ := insertDirections A u s b period Finset.univ.toList
  apply finish z.closed z.old z.avg
  intro y g h
  obtain ⟨k,e⟩ := span (g⁻¹*h)
  have t : Tied C (∏ i, s i ^ k i) :=
    Tied.prod _ _ fun i _ => (passed i (by simp)).pow _
  rw [e] at t
  simpa only [mul_inv_cancel_left] using t y g

end FiniteStock.CubeMean
end
