module
public import RH.Bounds.PrimePowers.Transfer.UnitedSplitFormula
public import RH.Bounds.PrimePowers.Transfer.RampGeoGrid
public import RH.Bounds.PrimePowers.Transfer.RampTagsBase

/-! At the original crossing the last sample wins strictly.
A single tolerance controls the later changes of the intercepts. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Gain Primes
open scoped Classical
namespace RampGeo.Split
variable {t : Tent} {P d u : ℝ} {N : ℕ} {A : Grid N d u}
abbrev Index (N : ℕ) := Fin (N+1)

structure Plan (t : Tent) (A : Grid N d u) (P : ℝ) where
  η : ℝ
  s : ℝ
  c : Index N
  r : ℝ
  pos : 0 < r
  upper : η*(u+1) ≤ A.δ/2 ∧ η*(u+1) ≤ -t.f d ∧ η*(u+1) ≤ -t.g u ∧ η*(u+1) ≤ P/2
  good : ∀ θ : Index N → ℝ, (∀ i, θ i ∈ Set.Icc 0 r) →
    Good t (A.mesh.grid η) c s d u A.ρ η θ

def create (hp : 0 < P) (w : t.Window d u P) (A : Grid N d u)
    (cross : t.f (A.mesh.node (Fin.last N)) = t.g (A.mesh.node (Fin.last N))) :
    Plan t A P := by
  let tail := Finset.univ.inf' Finset.univ_nonempty (fun j : Option t.J => -(t.branch j).a)
  have ht0 : 0 < tail := by
    apply (Finset.lt_inf'_iff _).mpr
    intro j _
    apply neg_pos.mpr
    cases j with
    | none => exact t.row_neg
    | some j => exact t.side_neg j
  let slack := min (A.δ/2) (min (-t.f d) (min (-t.g u) (P/2)))
  have hu := w.pos.trans w.lt
  have up : 0 < u+1 := by positivity
  have hs : 0 < slack := lt_min (half_pos A.margin) (lt_min (neg_pos.mpr w.f_neg)
    (lt_min (neg_pos.mpr w.g_neg) (half_pos hp)))
  let η := min (slack / (u+1)) tail
  have hη : 0 < η := lt_min (div_pos hs up) ht0
  have small : η*(u+1) ≤ slack := (le_div_iff₀ up).mp (min_le_left ..)
  simp only [slack,le_min_iff] at small
  let r := A.mesh.room η
  have hr := A.mesh.room_pos w.pos w.lt A.positive hη
  refine ⟨η,A.mesh.node (Fin.last N), Fin.last N,r,hr,small,?_⟩
  intro θ hθ
  refine ⟨w.pos.trans_le (A.mesh.low _),cross,
    A.mesh.valid w.pos w.lt A.positive hη θ hθ,?_,?_,
    A.mesh.last_slope (Bend.rate_pos hu hη),?_⟩
  · intro i
    have h₀ := (t.head_le 0 i).trans (t.f_mono w.pos.le)
    rw [Line.apply_zero] at h₀
    linarith only [small.2.1, h₀, mul_pos hη hu]
  · intro j
    have le : η ≤ -(t.branch j).a := (min_le_right _ _).trans
      (Finset.inf'_le _ (Finset.mem_univ j))
    linarith only [le]
  · exact A.mesh.top w.pos w.lt hη θ hθ le_rfl

namespace Plan
variable (a : Plan t A P)
abbrev Offset (a : Plan t A P) := {θ : Index N → ℝ // ∀ i, θ i ∈ Set.Icc 0 a.r}
def zero : a.Offset := ⟨0,fun _ => ⟨le_rfl,a.pos.le⟩⟩
def atPrice (θ : a.Offset) := (a.good θ.val θ.prop).tent

lemma formula (θ : a.Offset) (x : ℝ) : (a.atPrice θ).W x =
    t.W x + (A.mesh.grid a.η).value
      θ.val x :=
  ((a.good θ.val θ.prop).formula x).1

lemma rise (θ : a.Offset) {x : ℝ} (h : t.f x ≤ t.g x) :
    (a.atPrice θ).f x ≤ (a.atPrice θ).g x := (a.good θ.val θ.prop).same_side h

lemma dummy (θ : a.Offset) (z : ℝ) : (a.atPrice θ).mask.dummy z = t.mask.dummy z :=
  (a.good θ.val θ.prop).dummy z

lemma small (θ : a.Offset) (w : t.Window d u P) {x : ℝ} (hx : x ∈ Set.Icc d u) :
    (a.atPrice θ).W x < t.W x + a.η*(u+1) := by
  rw [a.formula]
  have ok := a.good θ.val θ.prop
  have hp := (ok.valid.slope_mem a.c).1
  have hη := lt_of_le_of_lt hp (ok.valid.slope_mem a.c).2
  exact add_lt_add_right ((ok.valid.value_mem (w.pos.le.trans hx.1)).2.trans_le
    (mul_le_mul_of_nonneg_left (by gcongr; exact hx.2) hη.le)) _

lemma cut (θ : a.Offset) (w : t.Window d u P) : (a.atPrice θ).ValidCut d := by
  have h := a.rise θ w.f_lt.le
  refine ⟨w.pos,?_,h⟩
  have le := a.small θ w (Set.left_mem_Icc.mpr w.lt.le)
  rw [Tent.W,min_eq_left h,Tent.W,min_eq_left w.f_lt.le] at le
  linarith only [le,a.upper.2.1]

lemma interval (θ : a.Offset) (w : t.Window d u P) {x : ℝ}
    (hx : 0 < (a.atPrice θ).W x) : x ∈ Set.Icc d u := by
  have left := le_of_not_gt fun h => hx.not_ge ((a.cut θ w).nonpos h.le)
  refine ⟨left,le_of_not_gt fun h => ?_⟩
  have g : 0 < (a.atPrice θ).g u :=
    hx.trans_le ((min_le_right ..).trans ((a.atPrice θ).g_anti h.le))
  have ok := a.good θ.val θ.prop
  have le : (a.atPrice θ).g u ≤ t.g u + (A.mesh.grid a.η).value
      θ.val u := by
    rw [show (a.atPrice θ).g u = _ from ok.side_eq]
    exact add_le_add le_rfl (Bend.piece_le_value ..)
  have small := (ok.valid.value_mem (w.pos.trans w.lt).le).2
  exact g.not_ge (le.trans (by linarith only [small,a.upper.2.2.1]))

lemma bound (θ : a.Offset) (w : t.Window d u P) (hp : 0 < P) (x : ℝ) :
    (a.atPrice θ).W x ≤ P := by
  rcases le_or_gt ((a.atPrice θ).W x) 0 with hn|hp'
  · exact hn.trans hp.le
  linarith only [w.bound x,a.small θ w (a.interval θ w hp'),a.upper.2.2.2]

lemma anchor (θ : a.Offset) {x : ℝ} (h : 0 < t.W x) : t.W x ≤ (a.atPrice θ).W x := by
  have hx : 0 ≤ x := le_of_not_gt fun lt =>
    h.not_ge ((min_le_left ..).trans ((t.f_mono lt.le).trans t.f_neg.le))
  rw [a.formula]
  exact le_add_of_nonneg_right ((a.good θ.val θ.prop).valid.value_mem hx).1

end Plan
end RampGeo.Split
end
