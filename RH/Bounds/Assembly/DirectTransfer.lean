module
public import RH.Bounds.Assembly.SectorIndex
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

variable (D : Paired Z j ρ G)
variable {L α : Type} [Fintype L] [Fintype α]
    (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ) (t : ℝ)

set_option maxHeartbeats 580000 in
lemma Paired.under_rate (a : (Ice.listFor ρ V M x t).LiveTest) {ε:ℝ} (he:0<ε) :
    ∀ᶠ z in G, D.sheet.net ρ V M x t a z ≤ rate j V M x t (riseIndex V M x t j a) (D.old z) + ε := by
  let n := a.val.1
  let d := a.val.2
  let A := Ice.listFor ρ V M x t
  let B := data j V M x t
  let T := (V.maskBose M x).graded t 1
  let Y := T.sectorView n d
  let U := Y.expand (T.sector n d)
  have eA : (A.sectorView n d).expand (A.sector n d) = ρ ∘ U :=
    lifted V M x t ρ (n:=n) d
  have eB : (B.sectorView n d).expand (B.sector n d) = j ∘ U :=
    lifted V M x t j (n:=n) d

  let C := ∑ i, (M i).dummy t

  have a₀ : (A.sectorView n d).expand (A.sector n d) ≠ 0 :=
    ((A.sectorView_separates _ _).expand_eq_zero _).not.mpr a.prop.2
  have nz : ρ ∘ U ≠ 0 := eA ▸ a₀
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr a.prop.1
  filter_upwards [D.under Y.layout U nz (mul_pos he pos)] with z h
  change (D.sheet.toFamily.real (A.sectorView n d).layout
      ((A.sectorView n d).expand (A.sector n d)) z + T.score d) / n - C ≤
    ((D.old z).H (ticket (B.sectorView n d).layout
        ((B.sectorView n d).expand (B.sector n d))) + T.score d) / n - C + ε
  rw [eA,eB]
  change (D.sheet.toFamily.real Y.layout (ρ ∘ U) z + T.score d) / n - C ≤
    ((D.old z).H (ticket Y.layout (j ∘ U)) + T.score d) / n - C + ε
  rw [D.sheet.toFamily.on_live _ _ nz, sub_add_eq_add_sub, sub_le_sub_iff_right,
    div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
  linarith only [h]

/-- Transfer only the sectors in the finite witness. All of them keep their
copy number, degree, and offset. Their simultaneous inequalities therefore
project to the same ordinary reading. -/
lemma Paired.direct_rates {A : Unified.Row K → ℝ} {c : ℝ}
    (h : Costs G (fun (_:Unit) z => A (D.old z)) (D.sheet.net ρ V M x t) c) :
    Costs (plus Z) (fun (_:Unit) => A) (rate j V M x t) c := by
  intro _ ε he
  obtain ⟨s,hs⟩ := h () _ (half_pos he)
  refine ⟨s.image (riseIndex V M x t j),?_⟩
  rw [← D.recover, eventually_map]
  have bound := (eventually_all_finset s).mpr fun a _ => D.under_rate V M x t a (half_pos he)
  filter_upwards [hs,bound] with z hz all
  obtain ⟨a,ha,l⟩ := hz
  exact ⟨_,Finset.mem_image_of_mem _ ha,by linarith only [l,all a ha]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
