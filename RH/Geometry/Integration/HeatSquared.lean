module
public import RH.Geometry.Integration.HeatUnitTurn
public import RH.Coefficients.Sectors.HeatCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single pair of meshes, with refinement ratio p+q, suffices for
the four weighted directions. The comparison does not divide by any length. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Filter
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid
open BoseInsertion
variable {Ω : Type*} {G : Filter Ω} {L : Ω → Plane → ℝ}

theorem square_upper (law : SubsetLaw G L)
    (even : ∀ z : Plane, ∀ᶠ u in G, L u (-z) = L u z)
    (scale : ∀ x : Plane, ∀ t : ℝ, 0 ≤ t → ∀ᶠ w in G, L w (t • x) = t * L w x)
    (nn : ∀ x, ∀ᶠ u in G, 0 ≤ L u x)
    (cap : ∀ x, ∃ B : ℝ, ∀ᶠ u in G, L u x ≤ B)
    (x y : Plane) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in G, L w ((p:ℝ) • x + (q:ℝ) • y)^2 + (p:ℝ)*q * L w (x-y)^2 ≤
      ((p:ℝ)+q) * (p * L w x^2 + q * L w y^2) + ε := by
  let z := (p:ℝ) • x + (q:ℝ) • y
  obtain ⟨a,ha⟩ := cap x
  obtain ⟨b,hb⟩ := cap y
  obtain ⟨c,hc⟩ := cap z
  obtain ⟨d,hd⟩ := cap (x-y)
  let B := max 1 (max (max a b) (max c d))
  have pos : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have α : max a b ≤ B := (le_max_left ..).trans (le_max_right ..)
  have β : max c d ≤ B := (le_max_right ..).trans (le_max_right ..)
  let H := 2 + (p:ℝ)*q + ((p:ℝ)+q)^2
  have hH : 0 < H := by unfold H; positivity
  let η := ε/4/H
  have hη : 0 < η := by unfold η; positivity
  have budget : H * η = ε/4 := mul_div_cancel₀ _ hH.ne'
  obtain ⟨δ,hδ,n,_,C,floor,fit⟩ := on_bound (q:=p+q)
    (fun _ h => square (by positivity) h) pos hη
  filter_upwards [HeatUnit.turn_sum hp hq law even scale x y hδ n _ hη,
    nn x,nn y,nn z,nn (x-y),ha,hb,hc,hd] with u step x0 y0 z0 w0 ax by' cz dw
  have ux := (abs_le.mp (fit _ x0 (ax.trans ((le_max_left ..).trans α))).2).2
  have uy := (abs_le.mp (fit _ y0 (by'.trans ((le_max_right ..).trans α))).2).2
  have lz := (abs_le.mp (fit _ z0 (cz.trans ((le_max_left ..).trans β))).1).1
  have lw := (abs_le.mp (fit _ w0 (dw.trans ((le_max_right ..).trans β))).1).1
  rw [Nat.cast_add] at ux uy
  change sum (L u z) δ n + _ ≤ _ at step
  change L u z ^ 2 + _ ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < C by linarith only [floor])
  unfold H at budget
  linarith only [step,budget,lz,mul_le_mul_of_nonneg_left floor he.le,
    mul_le_mul_of_nonneg_left ux (show 0 ≤ ((p:ℝ)+q)*p by positivity),
    mul_le_mul_of_nonneg_left uy (show 0 ≤ ((p:ℝ)+q)*q by positivity),
    mul_le_mul_of_nonneg_left lw (show 0 ≤ (p:ℝ)*q by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis.HeatGrid
end
