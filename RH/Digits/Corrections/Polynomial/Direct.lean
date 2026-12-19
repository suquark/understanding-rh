module
public import RH.Digits.Corrections.Evaluate.LinkMaster
public import RH.Digits.Corrections.Polynomial.Assemble
import all RH.Digits.Corrections.Polynomial.Assemble
public import RH.Digits.Corrections.Window.Template
import RH.Tactics.Scl

/-! Form one correction for the whole family of high digits. Its three
integer inputs determine the bins, the times, every coefficient and the
order of every sum. The proof uses the inequalities on the parameters
only to bound this expression and to verify its action on a window test. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open Fan Fan.IntegerPad Arithmetic Geometry Formula Window Series
open scoped Window.Sequence

@[expose] public def grid (q k : ℕ) : Formula.Grid (Bin (4000*k)) where
  cells := (ExactSites.bins _).all.dedup
  time := tick q k
  lower := 1 / (10 * (q : ℚ) * k)
  upper := 10 / ((q : ℚ) * k)

@[expose] public def compile {C : Type} [DecidableEq C]
    (m k B : ℕ) (g : Formula.Grid C) : Program C B :=
  Build.sum (balancedTable m k B) fun e =>
    Build.scale (coefficient B m k e) (Build.term g (4 * B) e)

@[expose] public def tree (q m B : ℕ) : Tree B (4 * m * B) :=
  compile m (4 * m * B) B (grid q (4 * m * B))

noncomputable section
private def clock (p : Params) : Setup where
  toParams := p
  C := Bin (4000*p.k)
  t := fun i => (tick p.q p.k i : ℝ)
  grid := grid p.q p.k
  distinct := List.nodup_dedup _
  all_cells i := List.mem_dedup.mpr ((ExactSites.bins _).cover i)
  grid_time _ := rfl
  grid_lower := by simp [grid, Params.a]
  grid_upper := by simp [grid, Params.b]
  cells := by
    have h' := grid_count p.B p.m (by have := p.q_lower; have := p.B_lower; omega) p.m_upper
    suffices h : (↑(4000*p.k:ℕ):ℝ) + 3 ≤ Real.exp ((p.B : ℝ)^4) by simpa using h
    unfold Params.k
    push_cast
    linarith only [h']
  span := by
    intro i j
    have h : H p - L p = 4 / p.q := by unfold H L ρ; ring
    exact (sub_le_sub (tick_bounds p i).2 (tick_bounds p j).1).trans_eq h

private theorem literal (p : Setup) :
    IsCorrection p.toParams p.t (compile p.m p.k p.B p.grid) := by
  have ht := Window.hasTemplate.{0, 0} (t := p.t) (a := p.a) (b := p.b)
    (m := p.m) (B := p.B) (k := p.k)
    (by scl only [p.lower]) (by scl only [p.lower]) rfl
    (by scl unfold [Params.a, Params.k] only [p.lower])
    (by scl unfold [Params.a, Params.b, Params.k] only [p.lower])
    (by
      intro i j
      refine (p.span _ _).trans_lt ?_
      scl unfold [Params.b, Params.k] only [p.lower])
  obtain ⟨hcard, hb, hc, hcand⟩ := ht
  have hd : 0 < (total p).deg := by
    change 0 < 2 * p.k
    scl unfold [Params.k] only [p.lower]
  have hf : Rep (p := p) (7 * rounds p + 13) (total p)
      (∑ e ∈ balancedTable p.m p.k p.B,
        coefficient p.B p.m p.k e • (fun τ => e.eval p.t p.a p.b τ.T))
      (compile p.m p.k p.B p.grid) := by
    unfold compile
    apply Rep.sum hd (hcard.trans (le_max_right ..))
    intro e he
    apply (rep_term p e (hb _ he)).zsmul
    apply (hc e).trans
    change 2 ^ (12 * p.k) ≤ p.base ^ (2 * p.k)
    rw [show 12 * p.k = 6 * (2 * p.k) from by omega, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide) p.base_ge) _
  refine {
    deg := hf.deg
    cost := hf.cost
    homogeneous := hf.homogeneous
    leaves := (Nat.cast_le.mpr hf.leaves).trans (leaves_bound p)
    mass := (Nat.cast_le.mpr hf.mass).trans (mass_bound p)
    forces := hf.forces trivial
    criterion := ?_
  }
  intro R _ T w test
  have he := hf.eq { R, T, commute := test.commute }
  simp only [Finset.sum_apply, Pi.smul_apply] at he
  rw [he]
  exact hcand T w test

public theorem tree_ok (p : Params) : Correct p (tree p.q p.m p.B) :=
  literal (clock p)

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
