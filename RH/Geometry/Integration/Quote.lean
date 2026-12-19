module
public import RH.Geometry.Integration.Bands
public import RH.Geometry.Approximation.Offers

public noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace ArcCost

theorem radial_bound {t : ℝ} (ht : 0 < t) {g : Plane → ℝ} {v : ℝ}
    (hg : Allowance g v) (hn : ∀ p, 0 ≤ g p) {f : PL} (hf : Flat f)
    (hfg : ∀ p, f p ≤ g p) : quote t f ≤ v := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨u,hup,l,⟨a,b,ha,hb,hl,rfl⟩,hw⟩ := finite_hinge_bounds hf ht ε he
  have e := hg.paid hn ht ha hb fun x => by
    have hy := hl x
    simp only [PL.add_apply,PL.neg_apply] at hy
    linarith only [hy,hfg x]
  exact (hf.le_offer ht hup).trans (by linarith only [hw,e])

theorem radial_excess {t : ℝ} (ht : 0 < t) {g : Plane → ℝ} {v : ℝ}
    (hg : Allowance g v) (hn : ∀ p, 0 ≤ g p) {D G : PL}
    (h : D 0 < G 0) (upper : ∀ p, D p ≤ G p + g p) : quote t (D-G)⁺ ≤ v :=
  radial_bound ht hg hn (Flat.excess h) fun p =>
    max_le (sub_le_iff_le_add'.mpr (upper p)) (hn p)

/-- A bounded change outside a disk costs at most πh/R, uniformly in the
temperature. Keep the existing downstream allowance 16h/R. -/
theorem radial_cap {t : ℝ} (ht : 0 < t) {f : PL} (hf : Flat f) {R : ℝ} (hR : 0 < R)
    {h : ℝ} (hh : 0 < h) (ball : ∀ P : Plane, ‖P‖ ≤ R → f P ≤ 0) (top : ∀ P, f P ≤ h) :
    quote t f ≤ h * (16 / R) := by
  let g := fun P => (f P)⁺
  refine radial_bound ht (g:=g) ?_ (fun _ => posPart_nonneg _) hf (fun _ => le_posPart _)
  have small : Budget (inside g R) 0 := by
    apply Budget.disk
    intro r hr hr' x _
    exact posPart_nonpos.mpr (ball _ (by rwa [point_norm, abs_of_pos hr]))
  intro v hv
  refine ⟨_,small.beyond hR (M:=h) (fun P => max_le (top P) hh.le), le_trans ?_ hv.le⟩
  field_simp
  nlinarith [pi_le_four]

end ArcCost
