module
public import RH.Geometry.Sharing.Lanes.PaperDecode
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K : Subfield ℂ} [NumberField K] {L X I : Type} [Finite L] [Finite X] [Finite I]
  (Z : Kit K)

abbrev reading (a : Graded K L X I) (r : a.LiveTest) (u : Unified.Row K) : ℝ :=
  a.evaluation r u.H

theorem read_single {L' X' I' : Type} [Finite L'] [Finite X'] [Finite I']
    (a : Graded K L X I) (b : Graded K L' X' I')
    (h : ∀ n d, ∃ e, (seen (a.sectorView n e) (a.sector n e)).Res
        (seen (b.sectorView n d) (b.sector n d)) ∧ b.score d ≤ a.score e) :
    Costs (plus Z) b.reading a.reading 0 := by
  apply Costs.of_le
  intro r
  obtain ⟨⟨n,d⟩,hn,live⟩ := r
  obtain ⟨e,res,le⟩ := h n d
  have ha := (a.test_ne).mp (res.ne ((b.test_ne).mpr live))
  refine ⟨⟨⟨n,e⟩,hn,ha⟩,?_⟩
  filter_upwards [qres Z res] with u h
  rw [add_zero]
  exact div_le_div_of_nonneg_right (add_le_add h le) (Nat.cast_nonneg n)

theorem finite_visible {C J : Type} [Fintype C]
    (a : Graded K (L × C) X I) (b : Graded K L X I)
    (hrow : a.row = b.row) (htap : a.tap = b.tap) (hscore : a.score = b.score)
    (hcoeff : ∀ l c, a.coeff (l, c) = b.coeff l)
    (V : View Plane L) (s : Plane) (g : L → J)
    (ha : V.comap Prod.fst ≤ a.label)
    (hb : b.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : a.label.Has s (fun z => fun j : Set.range g => D z j))
    (hdecode : ∀ l (j : Set.range g), ∑ c, A (l,c) * D (l,c) j = if g l = j then 1 else 0) :
    Costs (plus Z) b.reading a.reading 0 := by
  exact read_single Z a b fun n d => ⟨d,contract_visible a b hrow htap hcoeff
    V s g ha hb A D hD hdecode n d, by rw [hscore]⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
