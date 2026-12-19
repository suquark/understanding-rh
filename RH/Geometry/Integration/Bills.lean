module
public import RH.Geometry.Integration.Compare
public import RH.Geometry.Approximation.Hinge

@[expose] public noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
namespace ArcCost

def charge (p : Pair) (r : ℝ) := ‖p.site‖ * arc (-p.b/‖p.site‖) r

def bill (A : List Pair) (r : ℝ) := (A.map (fun p => charge p r)).sum

theorem charge_ok {p : Pair} {t : ℝ} (ht : 0 < t) (hp : p.b < 0) :
    Response (rate t) (charge p) (wireQuote t p) := by
  unfold charge
  by_cases z : p.site = 0
  · simpa [wireQuote,z] using Response.zero (rate t)
  have n := norm_pos_iff.mpr z
  have hy : 0 < -p.b/‖p.site‖ := div_pos (neg_pos.mpr hp) n
  simpa only [potential, neg_div, neg_neg, one_div, log_inv, div_right_comm p.b t,
    wireQuote] using (Response.ramp ht hy).scale ‖p.site‖

theorem bill_ok {A : List Pair} {t : ℝ} (ht : 0 < t) (h : ∀ p ∈ A, p.b < 0) :
    Response (rate t) (bill A) (quoteList t A) := by
  induction A with
  | nil => unfold bill; simpa using Response.zero (rate t)
  | cons p A ih =>
    simp only [List.forall_mem_cons] at h
    rw [quoteList_cons,add_comm]
    exact (charge_ok ht h.1).add (ih h.2)

theorem bill_le {A B : List Pair} {t : ℝ} (ht : 0 < t) (ha : ∀ p ∈ A, p.b < 0)
    (hb : ∀ p ∈ B, p.b < 0) {g : ℝ → ℝ} {M : ℝ} (q : Response cap g M)
    (h : ∀ r, 0 < r → bill A r - bill B r ≤ g r) (j : ∀ r, 0 < r → 0 ≤ g r) :
    quoteList t A - quoteList t B ≤ M :=
  ((bill_ok ht ha).sub (bill_ok ht hb)).compare ht q h j

end ArcCost
