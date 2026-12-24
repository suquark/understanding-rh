module
public import RH.Coefficients.Sectors.HeatGrid
public import RH.Geometry.Sharing.Lanes.PaperPanel

/-! Recover a row-dependent pressure by testing a finite list chosen before the row. -/
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
open Filter Panel
open scoped Classical
variable {Ω : Type*} {I : Type} {G : Filter Ω} {L : Ω → ℝ} {A : I → Ω → ℝ}
    {B b : ℝ}

/-- The point in the list can depend on the row. Its finite range is fixed first. -/
theorem wire_rows (hB : 0 < B) (hb : b < 0)
    (hL : ∀ᶠ u in G, 0 ≤ L u ∧ L u ≤ B)
    (upper : ∀ i, ∃ n, 0 < n ∧ ∃ d, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u in G, |A i u - wireRate (L u) b n d| ≤ ε)
    (lower : ∀ n, 0 < n → ∀ d, ∃ i, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ u in G, |A i u - wireRate (L u) b n d| ≤ ε) :
    showRows G A = showRows G (fun _ : Unit => fun u => wireValue (L u) b) := by
  rw [matchRows]
  constructor
  · intro i ε he
    obtain ⟨n, hn, d, h⟩ := upper i
    refine ⟨{()}, ?_⟩
    filter_upwards [hL, h ε he] with u hu hε
    exact ⟨(), by simp, by linarith only [(abs_le.mp hε).2, wire_rate_le hu.1 hb hn d]⟩
  intro _ ε he
  obtain ⟨S, hS, menu⟩ := wire_menu hB hb he
  choose f hf using fun j : ↥S => lower j.val.1 (hS j j.property) j.val.2
  refine ⟨Finset.univ.image f, ?_⟩
  filter_upwards [hL, eventually_all.mpr (fun j : ↥S => hf j _ (half_pos he))] with u hu hε
  obtain ⟨j, hj, hl⟩ := menu (L u) hu.1 hu.2
  exact ⟨f ⟨j,hj⟩, Finset.mem_image_of_mem f (Finset.mem_univ _),
    by linarith only [hl, (abs_le.mp (hε ⟨j,hj⟩)).1]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
