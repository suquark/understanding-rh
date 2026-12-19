module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Geometry.Geometry
public import RH.Digits.Corrections.Expansion.Run
public import RH.Digits.Corrections.Window.API
public import RH.Digits.Labels.ResidueRows

/-!
# Peeling the clock correction

We must verify the free knowledge required in "Peel". Computations
here take place in the residue ring at the *full* precision of this
requirement, not just in the residue field.

We follow the cell decomposition argument, simplified by projecting
to fast-displacement blocks in the design of the expression itself.
This avoids any need for auxiliary splits. Indeed the expression is
built so as to insert that projection at one of the *pads*. After the
low residue copies, each pad is almost stationary by the clock. Thus
the block operation (multiply by that pad, split, and keep only
the requested output cell) allows reaching the given cell only with
data that are already known to the required precision.

This file is about free knowledge in a run over the residue ring,
not a matrix identity. It is crucial that after building a formula
with the projection in the first place, we no longer need to worry
about justification of the projection in this run. The projected
expression's identity as required for the tag test is dealt with
elsewhere.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace PeelGeom

/-- Rows reached from uncertain inputs without traversing a protected block.
A zero coefficient and a masked row cannot transmit uncertainty. -/
def exposed {C L : Type} (hit : C → C → L → Prop) : Expr C L → (C → Prop) → C → Prop
  | .diag z keep, bad, i => bad i ∧ keep i = true ∧ z ≠ 0
  | .block dst src l, bad, i => i = dst ∧ bad src ∧ ¬hit dst src l
  | .add F G, bad, i => exposed hit F bad i ∨ exposed hit G bad i
  | .mul F G, bad, i => exposed hit F (exposed hit G bad) i

private theorem no_input {C L : Type} {hit : C → C → L → Prop}
    (e : Expr C L) {bad : C → Prop} (h : ∀ i, ¬ bad i) :
    ∀ i, ¬ exposed hit e bad i := by
  induction e generalizing bad with
  | diag => exact fun i hi => h i hi.1
  | block => exact fun _ hi => h _ hi.2.1
  | add _ _ ih jh => exact fun i hi => hi.elim (ih h i) (jh h i)
  | mul _ _ ih jh => exact ih (jh h)

/-- The original syntactic test implies the weaker row condition. -/
theorem forces_safe {C L : Type} {hit : C → C → L → Prop}
    {e : Expr C L} (ok : e.Forces hit) (bad : C → Prop) :
    ∀ i, ¬ exposed hit e bad i := by
  induction e generalizing bad with
  | diag => exact fun _ hi => hi.2.2 ok
  | block => exact fun _ hi => hi.2.2 ok
  | add _ _ ih jh => exact fun i hi => hi.elim (ih ok.1 bad i) (jh ok.2 bad i)
  | mul F G ih jh =>
    rcases ok with left | right
    · exact ih left _
    · exact no_input F (jh right bad)

variable {p : Params} {C : Type} {u : Plane → ℝ} {inside : C → Set Plane}
  {time : C → ℝ} {ends : Finset C} {h : Plane → ℝ}
  (geo : PeelGeom p u inside time ends h)
  {w : C → Plane → ℝ}
  (wbig : ∀ i P, P ∉ inside i → p.Z * ‖P‖ ≤ w i P)

variable {E : Type} {V : View Plane E} {n : ℕ}

include geo wbig

variable (disj : ∀ i j P, P ∈ inside i → P ∈ inside j → i = j)

variable [Fact p.q.Prime]

variable (cw : ∀ i, View.Knows.OnCell (w i))
include cw

include disj in
/-- Use one common support function to read every digit of the split,
then restrict the assertion to the destination cell. -/
private theorem component [Fintype C] {y : E → ZMod (p.q ^ n)} {ys : C → E → ZMod (p.q ^ n)}
    (hs : IsSplit (fun i x => V.Knows p.q x (w i)) y ys) (i : C) {f : Plane → ℝ}
    (hy : V.Knows p.q y f) (cf : View.Knows.OnCell f) (bound : ∀ P, f P ≤ p.Z * ‖P‖)
    (hf : ∀ P ∈ inside i, h P ≤ f P) :
    V.Knows p.q (ys i) h := by
  rw [← hs.sum_eq] at hy
  have hit : V.Knows p.q (ys i) f := by
    refine View.Knows.split cf cw hs.held hy ?_ i
    intro j P
    by_cases hp : P ∈ inside j
    · exact .inr fun r ne => (bound P).trans (wbig r P fun hr => ne (disj r j P hr hp))
    · exact .inl ((bound P).trans (wbig j P hp))
  refine (hit.join (hs.held i) cf (cw i)).weaken fun P => ?_
  by_cases hP : P ∈ inside i
  · exact le_max_of_le_left (hf P hP)
  · exact le_max_of_le_right ((geo.wall P).trans (wbig i P hP))

variable (cu : View.Knows.OnCell u)
include cu

variable [Fintype C] [DecidableEq C]
    {operand : Letter p.B → E → ZMod (p.q ^ n)}
    (hu : ∀ l, V.Knows p.q (operand l) u)
    (hr : ∀ j, V.Knows p.q (operand (.pad j)) (fun Q => max (p.V * Q 0) 0))

include disj hu hr

/-- Keep the cell wall for every row and the extra profile exactly where
there is no surviving path from the initial set of uncertain rows. -/
private theorem run_rows {x y : C → E → ZMod (p.q ^ n)} {e : Expr C (Letter p.B)}
    (run : Run (fun i x => V.Knows p.q x (w i)) operand e x y)
    (walls : ∀ i, V.Knows p.q (x i) (w i))
    (bad : C → Prop) (free : ∀ i, ¬bad i → V.Knows p.q (x i) h) :
    ∀ i, V.Knows p.q (y i) (w i) ∧
      (¬ exposed (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src) e bad i →
        V.Knows p.q (y i) h) := by
  induction run generalizing bad with
  | diag z keep x =>
    intro i
    refine ⟨(walls i).zsmul _, fun no => ?_⟩
    dsimp only
    by_cases hk : keep i = true
    · rw [ite_eq_left hk]
      by_cases hz : z = 0
      · rw [hz, zero_smul]
        exact .zero
      exact (free i (fun hb => no ⟨hb, hk, hz⟩)).zsmul _
    · rw [ite_eq_right hk, zero_smul]
      exact .zero
  | @block dst src l x ys hs =>
    intro i
    rw [Pi.single_apply]
    split
    · rename_i eq
      subst i
      refine ⟨hs.held dst, fun no => ?_⟩
      by_cases hit : l.isPad ∧ p.a ≤ time dst - time src
      · obtain ⟨⟨j, rfl⟩, fast⟩ := hit
        obtain ⟨f,cf,bound,first,last,price⟩ := geo.separator src dst fast
        have read : V.Knows p.q (x src) f := by
          refine (walls src).weaken_pos fun P => ?_
          by_cases hp : P ∈ inside src
          · exact le_max_of_le_right (first P hp)
          · exact le_max_of_le_left ((bound P).trans (wbig src P hp))
        have pad : View.Knows.OnCell (fun Q => max (p.V * Q 0) 0) := by
          refine ⟨Cell.seg !₂[p.V,0],funext fun P => ?_⟩
          simp [Cell.support_seg,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
        have aux := ((hu _).join (hr j) cu pad).weaken
          (g:=f) (fun P => (price P).trans (max_le_max le_rfl (le_max_left ..)))
        exact component geo wbig disj cw hs dst (aux.mul read) cf bound last
      · have hm : V.Knows p.q (operand l * x src) h :=
          ((hu l).weaken geo.letter).mul
            (free src (fun hb => no ⟨rfl, hb, hit⟩))
        exact component geo wbig disj cw hs dst hm geo.shape geo.wall (fun _ _ => le_rfl)
    · exact ⟨.zero, fun _ => .zero⟩
  | add _ _ ihf ig =>
    intro i
    obtain ⟨wf, ff⟩ := ihf walls bad free i
    obtain ⟨wg, fg⟩ := ig walls bad free i
    exact ⟨wf.add wg, fun no => (ff (fun b => no (.inl b))).add (fg (fun b => no (.inr b)))⟩
  | @mul F G _ _ _ _ _ ihf ig =>
    have mid := ig walls bad free
    exact ihf (fun i => (mid i).1) _ (fun i => (mid i).2)

/-- If all pads are revealed at the low site, the end-cell sum of the correction
is freely readable on the positive-horizontal profile. -/
theorem peel_ends (horiz : ∀ P : Plane, P 0 ≤ p.Z * ‖P‖)
    {e : Expr C (Letter p.B)} {anchor r : E → ZMod (p.q ^ n)}
    (safe : ∀ i ∈ ends, ¬ exposed (fun dst src l => l.isPad ∧ p.a ≤ time dst - time src) e (fun _ => True) i)
    (trace : Trace (fun i x => V.Knows p.q x (w i)) operand anchor e ends r) :
    V.Knows p.q r (fun P => max (P 0) 0) := by
  obtain ⟨x, y, init, run, rfl⟩ := trace
  refine .sum fun i hi => ?_
  obtain ⟨wall, free⟩ := run_rows geo wbig disj cw cu hu hr run init.held
    (fun _ => True) (fun _ hbad => (hbad trivial).elim) i
  apply ((free (safe i hi)).join wall geo.shape (cw i)).weaken
  intro P
  refine max_le ?_ ((geo.nonneg P).trans (le_max_left ..))
  by_cases hP : P ∈ inside i
  · exact (geo.read i hi P hP).trans (le_max_left _ _)
  · exact (horiz P).trans ((wbig i P hP).trans (le_max_right _ _))

end PeelGeom

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
