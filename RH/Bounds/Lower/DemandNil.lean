-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.Lower.DemandCenter
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Bounds.PrimePowers.Readout.Change
public import RH.Coefficients.Weights.FireRadius
public import RH.Bounds.PrimePowers.Balance.SectorDominance
import RH.Coefficients.Bose.Basic
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

open Graded Panel Bose Bose.Paper
variable {R : Type} [CommRing R] (ρ : R →+* k) {t : ℝ} [Nonempty E]

attribute [local implicit_reducible] Bose.empty Bose.map

lemma under_empty (V : View Plane E) :
    showRows G (fun (_ : Unit) => b.center V) ≤ b.toFamily.bose ρ t (Bose.empty R V) := by
  let p := b.toFamily
  let A : Graded k E Empty Empty := ((Bose.empty R V).map ρ).graded t
  let d : Deg Empty Empty := 0
  let : Unique (Word 1 d) :=
    ⟨⟨⟨fun _ => 0,Subsingleton.elim ..⟩⟩,fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  have coeff (x : E) : A.coeff x 0 = 1 := by
    simp [A,Bose.graded,Bose.powers]
  have ones : A.sector 1 d = 1 := by
    funext z
    have eq (j : Fin 1) : z.2.val j = 0 := Subsingleton.elim ..
    simp [Graded.sector,eq,coeff]
  let i : A.LiveTest := ⟨⟨1,d⟩,one_pos,by rw [ones]; exact one_ne_zero⟩
  let f : (Fin 1 → E) × Word 1 d ≃ E :=
    ⟨fun x => x.1 0,fun x => (fun _ => x,default),
      fun _ => Prod.ext (funext fun j => congrArg _ (Subsingleton.elim 0 j)) (Subsingleton.elim ..),
      fun _ => rfl⟩
  have res : (A.sectorView 1 d).IRes (Family.disc (trivAV_ultra k)) (A.sector 1 d) V.center 1 := by
    refine View.ires_equiv _ f (fun _ _ _ h => h.1 0) ?_
    intro x
    rw [ones]
    rfl
  change showRows G _ ≤ showRows G (p.grade A)
  apply le_rows.mpr
  refine Costs.of_le fun _ => ⟨i,?_⟩
  filter_upwards [p.view_ires (trivAV_ultra k) res] with u g
  have nz := ((A.sectorView_separates 1 d).expand_eq_zero _).not.mpr i.prop.2
  change b.cost V.center 1 u ≤ _ at g
  rw [← b.coe_center, Family.view, read_of _ nz, WithBot.coe_le_coe] at g
  change b.center V u ≤ (p.real (A.sectorView 1 d).layout
    ((A.sectorView 1 d).expand (A.sector 1 d)) u + A.score d) / (1:ℕ) + 0
  rw [p.on_live _ _ nz,show A.score d = 0 from map_zero A.score]
  simpa using g

lemma under_masks {α : Type} [Finite α] (V : View Plane E) (M : α → Mask)
    (x : α → E → R) (ht : 0 < t) :
    showRows G (fun (_ : Unit) => b.center V) + value G (Bose.Paper.bill M t) ≤
      b.toFamily.bose ρ t (V.maskBose M x) := by
  let p := b.toFamily
  have lo : Lower (p.readout ρ t (trivAV_ultra _) (L:=E)) t :=
    finite_lower p ρ (trivAV_ultra _) b.calibrated (fun _ => trivAV_le_one _) ht E
  exact (add_le_add_left (b.under_empty (t:=t) ρ V) (value G (Bose.Paper.bill M t))).trans
    (family_lower _ (Bose.empty R V) M (fun i => Signal.C (x i)) lo)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
