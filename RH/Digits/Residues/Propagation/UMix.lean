module
public import RH.Digits.Residues.Propagation.URates
import RH.Coefficients.Wires.FireMid
import RH.Coefficients.Weights.FireScalar
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
open Bose
variable {J} {X α : Type} [Finite X] [Finite α]
    {T : Bose (ZMod q) E X}
    {d : ℝ} {b c : Ω → ℝ}

lemma from_grid {a : Graded (ZMod q) E X α} :
    (J.toFamily.graded a + value G (-d)) ≤ showRows G (fun _ : Unit => b) ↔
      ∀ i : a.LiveTest, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in G,
      J.toFamily.grade a i z ≤ b z + d + ε := by
  rw [Family.graded,add_value,le_rows]
  constructor
  · intro f i ε he
    obtain ⟨s,a⟩ := f i ε he
    filter_upwards [a] with z v
    obtain ⟨_,_,g⟩ := v
    linarith only [g]
  · intro f i ε he
    refine ⟨{()},?_⟩
    filter_upwards [f i ε he] with z hi
    exact ⟨(),Finset.mem_singleton_self _,by linarith only [hi]⟩

theorem mix {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {d₁ d₂ : ℝ} (hd : d = u*d₁ + v*d₂)
    (hr : ∀ i, u • r₁ i + v • r₂ i = T.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = T.loc i)
    (h₁ : ((meter J t E).run (T.place r₁ a₁) + value G (-d₁)) ≤
      showRows G (fun _ : Unit => b))
    (h₂ : ((meter J t E).run (T.place r₂ a₂) + value G (-d₂)) ≤
      showRows G (fun _ : Unit => c)) :
    ((meter J t E).run T + value G (-d)) ≤
      showRows G (fun _ : Unit => fun z => u * b z + v * c z) := by
  let ρ := RingHom.id (ZMod q)
  change ((T.place r₁ a₁).fire J.toFamily ρ t 1 + value G (-d₁)) ≤ _ at h₁
  change ((T.place r₂ a₂).fire J.toFamily ρ t 1 + value G (-d₂)) ≤ _ at h₂
  change (T.fire J.toFamily ρ t 1 + value G (-d)) ≤ _
  rw [← hotGrid_fire,from_grid] at h₁ h₂ ⊢
  have motion := fire_mix J.toFamily ρ (trivAV_ultra _) t T r₁ r₂ a₁ a₂ 1 hu hv hs
  rw [show u • r₁ + v • r₂ = T.row from funext hr,
      show u • a₁ + v • a₂ = T.loc from funext ha,show T.place T.row T.loc = T from rfl] at motion
  intro i ε he
  obtain ⟨a,b',cmp⟩ := motion i (ε/2) (half_pos he)
  filter_upwards [cmp, h₁ a _ (half_pos he), h₂ b' _ (half_pos he)] with z g a₁ a₂
  rw [hd]
  linear_combination g + u * a₁ + v * a₂ + (ε / 2) * hs
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
