module
public import RH.Geometry.Integration.Response

@[expose] public noncomputable section
open Real Set Topology Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
namespace ArcCost

def Response (ρ f : ℝ → ℝ) (v : ℝ) :=
  ∃ g : ℝ → ℝ, (∀ s, 0 < s → Total 0 s (fun u => f (root s u)) (g s)) ∧
    Forever (fun s => ρ s * g s) v

def rate (t s : ℝ) := weight t s * (2/π)
def cap (s : ℝ) := (4/π)/s^3

namespace Response
variable {ρ f g : ℝ → ℝ} {v w t y : ℝ}

lemma zero (ρ : ℝ → ℝ) : Response ρ (fun _ => 0) 0 :=
  ⟨fun _ => 0,fun s _ => Total.zero 0 s,Forever.zero.congr fun _ _ => (mul_zero _).symm⟩

lemma add (u : Response ρ f v) (q : Response ρ g w) :
    Response ρ (fun x => f x + g x) (v+w) := by
  obtain ⟨P,p,e⟩ := u
  obtain ⟨Q,h,j⟩ := q
  exact ⟨fun s => P s + Q s, fun s hs => (p s hs).add (h s hs),
    (e.add j).congr fun _ _ => (mul_add ..).symm⟩

lemma scale (u : Response ρ f v) (c : ℝ) :
    Response ρ (fun x => c * f x) (c*v) := by
  obtain ⟨P,p,e⟩ := u
  exact ⟨fun s => c * P s, fun s hs => (p s hs).scale c,
    (e.scale c).congr fun _ _ => mul_left_comm _ _ _⟩

lemma sub (u : Response ρ f v) (q : Response ρ g w) :
    Response ρ (fun x => f x - g x) (v-w) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using u.add (q.scale (-1))

theorem ramp (ht : 0 < t) (hy : 0 < y) :
    Response (rate t) (arc y) (potential t y) := by
  refine ⟨_,fun _ hs => arc_total hy hs, (fee_total ht hy).congr ?_⟩
  intro s _
  unfold rate
  field_simp; norm_num

theorem stair (hy : 0 < y) : Response cap (jump y) (1/y) :=
  ⟨_,fun _ hs => jump_total hy hs,step_total hy⟩

theorem compare (ht : 0 < t) (u : Response (rate t) f v) (q : Response cap g w)
    (h : ∀ r, 0 < r → f r ≤ g r) (j : ∀ r, 0 < r → 0 ≤ g r) : v ≤ w := by
  obtain ⟨P,p,e⟩ := u
  obtain ⟨Q,b,d⟩ := q
  apply e.compare d
  intro s hs
  have h₁ := (p s hs).compare (b s hs) hs.le fun x hx => h _ (root_pos hx.1.le hx.2)
  have h₂ := (Total.zero 0 s).compare (b s hs) hs.le fun x hx => j _ (root_pos hx.1.le hx.2)
  have ⟨hn,hw⟩ := weight_ok ht hs
  have h₃ : rate t s ≤ cap s := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 2/π)).trans_eq
    unfold cap
    field_simp; norm_num
  exact (mul_le_mul_of_nonneg_left h₁ (by unfold rate; positivity : 0 ≤ rate t s)).trans
    (mul_le_mul_of_nonneg_right h₃ h₂)

end Response
end ArcCost
