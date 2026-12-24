-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Digits.Residues.Propagation.URates
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
open Graded
attribute [local implicit_reducible] Bose.empty Bose.map
variable [Nonempty E]

theorem at_empty (T : View Plane E) (_ht : 0 < t) :
    (meter J t E).run (Bose.empty (ZMod q) T) = base J T := by
  let ρ := RingHom.id (ZMod q)
  let P := J.toFamily
  let A : Graded (ZMod q) E Empty Empty := ((Bose.empty _ T).map ρ).graded t
  have ones (x : E) : A.coeff x 0 = 1 := by simp [A,Bose.graded,Bose.powers]
  apply le_antisymm _ (J.under_empty (t:=t) ρ T)
  change showRows G (P.grade A) ≤ showRows G (fun _ : Unit => J.center T)
  refine le_rows.mpr <| Costs.of_le fun r => ⟨(),?_⟩
  let n := r.val.1
  let d := r.val.2
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0,Subsingleton.elim ..⟩⟩,fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  have res : (T.center.pow n).IRes (Family.disc (trivAV_ultra (ZMod q))) (tpow 1 n)
      (A.sectorView n d) (A.sector n d) := by
    refine View.ires_equiv (Family.disc (trivAV_ultra _)) (Equiv.prodUnique _ _).symm ?_ ?_
    · intro s x y f
      refine ⟨f,fun j => ?_⟩
      exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    intro x
    exact Finset.prod_congr rfl fun j _ =>
      (congrArg (A.coeff (x j)) (Subsingleton.elim _ 0)).trans (ones _)
  have live := Family.sector_live A r.prop.2
  have life : T.center.expand (1 : E → ZMod q) ≠ 0 :=
    (T.separates_center.expand_eq_zero _).not.mpr one_ne_zero
  filter_upwards [P.view_ires (trivAV_ultra _) res, P.view_pow (trivAV_ultra _) _ _ life n] with u g h
  rw [h,P.view_live _ _ live,WithBot.coe_le_coe] at g
  have se : P.seen T.center (1 : E → ZMod q) u = J.center T u := (J.center_eq T u).symm
  rw [se] at g
  change (P.real (A.sectorView n d).layout
    ((A.sectorView n d).expand (A.sector n d)) u + A.score d) / n ≤ J.center T u + 0
  rw [show A.score d = 0 from (congrArg A.score (Subsingleton.elim d 0)).trans (map_zero A.score),
    add_zero,add_zero,div_le_iff₀ (by exact_mod_cast r.prop.1 : 0 < (n:ℝ)),mul_comm]
  exact g

theorem null {T : View Plane E} : bound J T ∅ (J.center T) := by
  intro t ht α _ m x f δ hd source _
  have : IsEmpty α := ⟨fun i ↦ source i⟩
  simp only [count,measured,Readout.nil,Bose.Paper.bill,finsum_of_isEmpty,neg_zero,value_zero,
    add_zero,at_empty J T ht]
  exact le_rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
