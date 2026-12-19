module
public import RH.Digits.Residues.Propagation.DemandRowFrob
public import RH.Digits.Residues.Propagation.UInsert
import RH.Geometry.Reflection.Probes.ComparisonTaper
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    {J : Ice G (ZMod q)}

open scoped RealInnerProductSpace Topology
variable {κ : Type} [Nonempty E] [Finite κ]
    {T : View Plane E}
    {v : Plane} {f : PL} {δ A : ℝ}

theorem finite_cover
    (hf : f 0 ≤ 0) (hn : 0 < δ) (hA : 0 < A)
    (hc : FrobCover q (fun P => f P - δ) v A)
    (x : E → κ → ZMod q) {C : Ω → ℝ} {X : Batch q E}
    (useBand : singleBand x f ⊆ X) (pay : bound J T X C)
    : base J (T ⊔ View.copy v x) ≤ showRows G (fun _ : Unit => fun u => C u + Nat.card κ * δ) := by
  let t := A * q / δ
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  have ht : 0 < t := by unfold t; positivity
  have unit : A * q / t = δ := by unfold t; field_simp
  let z (i : κ) (e : E) := x e i
  obtain ⟨M,hi,lo⟩ := stage_spec (fun _ : κ => f) hn
  have hM (i : κ) : (M i).profile 0 < 0 :=
    (hi i 0).trans_lt ((sub_lt_self _ (half_pos hn)).trans_le hf)
  have bill := add_le_add_left
    (pay ht M z (fun _ => f) (half_pos hn) (fun i => useBand (singleBand_mem x f i)) hi)
    (value G (Nat.card κ * δ))
  have covered := batch_cover J ht hM hA T x (fun i => hc.mono (lo i))
  rw [unit] at covered
  rw [add_value] at bill
  exact covered.trans bill

/-- The copy and the implementation use the same row. The error σ pays
for passing from the panel inequality to a numerical bound on that row. -/
theorem completion
    {X : Batch q E} (hX : X.Finite) {C : Ω → ℝ} (pay : bound J T X C)
    (x : E → κ → ZMod q) (v : Plane)
    (g : PL) (hg0 : ∀ P, 0 ≤ g P)
    (hd : ∀ i, (paperDepth T X).Has ((paperDepth T X).ι (fun e => x e i)) g)
    {ρ : PL} (hρ : ρ.Homog) (hp : ∀ P, 0 ≤ ρ P)
    (bound : ∀ P, ‖P‖ = 1 → ρ P ≤ 1)
    (A : ℝ) (hA : 0 < A)
    (hAv : ∀ P, ⟪v, P⟫ ≤ A * ρ P) {e : ℝ} (he : 0 < e)
    {b : ℝ} (budget : ArcCost.Allowance ((ρ ⁻¹' Set.Icc 1 (q:ℝ)).indicator
      (fun P => max (⟪v, P⟫ - g P) 0)) b)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ y in G, J.center (T ⊔ View.copy v x) y ≤ C y + Nat.card κ * (b + e) + σ := by
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  simp_rw [max_comm _ (0 : ℝ)] at budget
  obtain ⟨f,d,c,hf,hd0,hc,cost,bill⟩ := shell_cover hq hρ hp v bound A hA hAv hg0 budget he
  simp_rw [max_comm (0 : ℝ)] at cost
  have both := extend_band hX x (hf.trans (hg0 0)) hd cost pay
  have ready := finite_cover hf hd0 hA hc x Set.subset_union_right both
  obtain ⟨_,ok⟩ := le_rows.mp ready () σ hσ
  filter_upwards [ok] with y ⟨_,_,hy⟩
  change J.center (T ⊔ View.copy v x) y ≤ C y + Nat.card κ * c + Nat.card κ * d + 0 + σ at hy
  linarith only [hy, mul_le_mul_of_nonneg_left bill (Nat.cast_nonneg (α:=ℝ) (Nat.card κ))]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
