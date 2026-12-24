module
public import Supplement.Matrix.MatrixFixed
public import RH.Certificates.Detection.RationalStop
import Mathlib.Tactic.Linarith

/-! A real counterexample to a closed interval bound yields a counterexample
with exact algebraic readings. This transfers the calibrated estimates to
*every* solution of the same finite batch. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open ExactPrice Algebraic

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}

theorem realize_extra (r : Batch Z) (u : Unified.Row K) (hu : Algebraic.Exact r u)
    (t : Test (Key K)) (ht : t.holds 0 (columns u)) :
    ∃ v, Algebraic.Exact r (response v) ∧ t.holds 0 (columns (response v)) := by
  let a := (pages r).both t
  let b := a.protect globalKey
  have base : (pages r).holds 0 (columns u) := (pages_ok ..).mpr hu.2
  have ok : b.holds 0 (columns u) := by
    apply Test.allow globalKey (t:=a) ⟨base,ht⟩ le_rfl
    rintro (x|x) hx
    · exact mul_nonneg (hu.1 x) (log_nonneg (by norm_num))
    cases hx
  obtain ⟨v,_,hv⟩ := Test.finds b (fun _ h => ⟨columns u,Test.mono _ _ ok h.le⟩)
  have whole : a.holds 0 (columns (response v)) := by
    rw [RationalOnly.read_clip]
    exact Test.accept globalKey hv
  refine ⟨v,⟨?_,(pages_ok ..).mp whole.1⟩,whole.2⟩
  intro i
  exact div_nonneg (le_max_left ..) (log_nonneg (by norm_num))

theorem between {x y : ℝ} (h : x < y) : ∃ c : Amount, x < c.val ∧ c.val < y := by
  have p : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨q,a,b⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right p).mpr h)
  refine ⟨Amount.scale q (Amount.ofNat 2),?_⟩
  rw [Amount.val_scale,Amount.val_nat,Nat.cast_ofNat]
  exact ⟨(div_lt_iff₀ p).mp a,(lt_div_iff₀ p).mp b⟩

theorem closed_interval (x : Lin (Key K)) {l h : ℝ}
    (bounds : ∀ᶠ u in plus Z, l ≤ x.eval (columns u) ∧ x.eval (columns u) ≤ h) :
    ∀ᶠ u in demand Z, l ≤ x.eval (columns u) ∧ x.eval (columns u) ≤ h := by
  apply (above Z).mpr
  filter_upwards [(above_plus Z).mp bounds] with r ok u hu
  constructor
  · by_contra! fail
    obtain ⟨a,ha,hb⟩ := between fail
    obtain ⟨v,hv,ht⟩ := realize_extra r u hu (.le x (.const a))
      ((Test.le_ok ..).mpr (sub_nonpos.mpr ha.le))
    exact hb.not_ge ((ok v hv).1.trans (sub_nonpos.mp ((Test.le_ok ..).mp ht)))
  by_contra! fail
  obtain ⟨a,ha,hb⟩ := between fail
  obtain ⟨v,hv,ht⟩ := realize_extra r u hu (.le (.const a) x)
    ((Test.le_ok ..).mpr (sub_nonpos.mpr hb.le))
  exact ha.not_ge ((sub_nonpos.mp ((Test.le_ok ..).mp ht)).trans (ok v hv).2)

theorem exact_value (x : Lin (Key K)) {c : ℝ}
    (bounds : ∀ᶠ u in plus Z, x.eval (columns u) = c) :
    ∀ᶠ u in demand Z, x.eval (columns u) = c := by
  have e := closed_interval x (l:=c) (h:=c) (bounds.mono fun _ h => ⟨h.ge,h.le⟩)
  exact e.mono fun _ h => h.2.antisymm h.1

theorem strict (x : Lin (Key K)) {c ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ u in plus Z, |x.eval (columns u)-c| < ε/2) :
    ∀ᶠ u in demand Z, |x.eval (columns u)-c| < ε := by
  have t := closed_interval x (l:=c-ε/2) (h:=c+ε/2)
    (h.mono fun _ g => by rw [abs_lt] at g; constructor <;> linarith)
  filter_upwards [t] with u h
  rw [abs_lt]
  constructor <;> linarith

variable [PrimeBase K] (Z : Kit K) (d : Unified.Task K) (p : ↥d.primes)
  {I : Type} [Fintype I] [Nonempty I]

theorem diagonal (x y : Grid) (s : I → ℕ) (h : ∀ i, s i ≠ 0)
    (hd : 0 < dist (Survey.site x) (Survey.site y)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in demand Z,
      |localPrice d p x y (fun i => (s i:K)) u -
        phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < ε :=
  strict (.mul d.rate (.var (Algebraic.P d p (entry x y fun i => (s i:K))))) he
    (rational_diagonal Z d p x y s h hd (half_pos he))

theorem point (x : Grid) (s : I → ℕ) (h : ∀ i, s i ≠ 0) :
    ∀ᶠ u in demand Z,
      localPrice d p x x (fun i => (s i:K)) u =
        -((d.rate:ℝ) * log (p.val.resPrime.val:ℝ) *
          Finset.univ.inf' Finset.univ_nonempty (fun i => padicValNat p.val.resPrime.val (s i))) :=
  exact_value (.mul d.rate (.var (Algebraic.P d p (entry x x fun i => (s i:K)))))
    (rational_point Z d p x s h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
