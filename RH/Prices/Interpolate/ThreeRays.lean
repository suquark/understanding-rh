module
public import RH.Prices.Interpolate.Balance

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows

variable {K T : Type} [Field K] {F : Filter (Obj K (Fin 4) → ℝ)}
  {G : Filter (Obj K T → ℝ)} {i : Fin 4 → T}

def excess (d : Distance T) (o x y : T) := d o x + d o y - d x y

def side (k : Bool) : Fin 4 := if k then 3 else 1

/-- Balancing the paths to one point leaves two possible witnesses. -/
lemma choose_side {d : Distance T} {g t : ℝ} {o : T} (m : IsPseudo d)
    (ab : Between d (i 0) (i 2) o t)
    (gaps : max (d (i 0) (i 1)+d (i 2) (i 3)) (d (i 0) (i 3)+d (i 2) (i 1)) + g ≤
      d (i 0) (i 2) + d (i 1) (i 3))
    (balanced : offset (fun a b => d (i a) (i b)) t ∈ Set.Icc 0 (g/2)) (gp : 0 ≤ g) :
    ∃ k, g/4 ≤ excess d o (i 0) (i (side k)) ∧
         g/4 ≤ excess d o (i 2) (i (side k)) := by
  have diff : excess d o (i 2) (i 1) - excess d o (i 0) (i 1) ∈ Set.Icc 0 (g/2) := by
    have eq : excess d o (i 2) (i 1) - excess d o (i 0) (i 1) =
        offset (fun a b => d (i a) (i b)) t := by
      unfold excess offset
      rw [m.comm o (i 0),ab.1,ab.2]
      ring
    rwa [eq]
  have left := (add_le_add_left (le_max_left _ _) _).trans gaps
  have right := (add_le_add_left (le_max_right _ _) _).trans gaps
  have tri := m.triangle (i 1) o (i 3)
  rw [m.comm (i 1) o] at tri
  have full : d o (i 0) + d o (i 2) = d (i 0) (i 2) := by
    rw [m.comm o (i 0),ab.1,ab.2]; ring
  by_cases yes : g/4 ≤ excess d o (i 0) (i 1)
  · exact ⟨false,yes,yes.trans (sub_nonneg.mp diff.1)⟩
  refine ⟨true,?_,?_⟩ <;> change g/4 ≤ excess d o _ (i 3)
  · have bound := diff.2
    unfold excess at *
    linarith only [right,tri,full,bound,yes]
  · unfold excess at *
    linarith only [left,tri,full,yes,gp]

lemma radii {d : Distance T} (m : IsPseudo d) {o x y : T} {r : ℝ}
    (e : r ≤ excess d o x y) : r/2 ≤ d o x ∧ r/2 ≤ d o y := by
  unfold excess at e
  constructor
  · linarith only [e,m.triangle o x y]
  · linarith only [e,m.triangle o y x,m.comm y x]

end InsertRows
