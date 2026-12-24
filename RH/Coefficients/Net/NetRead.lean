module
public import RH.Coefficients.Net.NetPlan
public import RH.Coefficients.Wires.FireLaw
public import RH.Bounds.PrimePowers.Balance.SectorBill
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}

open PriceDescent.Window (Family)
variable [Finite X] [Fact p.Prime] [Finite L] [CharZero K]
variable {α : Type} [Finite α] {U : Bose R L X}
variable {M N : α → Mask} {x : α → Signal R L X}

theorem Book.read {C : Tables G R K L p} (q : Book C.D U x M N)
    (hot : Family G C.P (id : Plane → Plane))
    (cold : Family G C.H (id : Plane → Plane))
    (cover : hot.Covers cold 0) (hc : IsNonarchimedean C.H)
    (eh : C.hot = (hot.readout C.D.φ C.t C.hs.ultra (L:=L)))
    (ec : C.cold = (cold.readout C.D.φ C.t hc (L:=L)))
    (hx : ∀ i, U.Read (x i) 0) (neg : ∀ i, (M i).profile 0 < 0) :
    measured C.hot U M x C.t ≤ measured C.cold U N x C.t + value G (q.account/C.t) := by
  let J := Σ i, q.J i
  let H (j : J) := q.H j.1 j.2
  let V := U.masks N x
  let next (i : α) := Signal.rename (Sum.inl : X → X ⊕ (Σ k, (N k).Y)) (x i)
  let v (j : J) := next j.1
  have origin (i : α) : V.Read (next i) 0 := (U.embeds_masks N x).read (hx i)
  have base (i : α) : V.Read (next i) (0 ⊔ (N i).profile) :=
    (origin i).sup (U.read_masks N x i)
  have dom : measured C.hot V M next C.t ≤ measured C.hot V H v C.t := by
    apply family_dom _ _ _ _ _ _ C.lh C.fh
    intro i
    let w (o : Option (q.J i)) := o.elim (0 ⊔ (N i).profile) (fun k => (q.H i k).profile)
    refine ⟨finSup w,Read.finSup ?_,(neg i).trans_le ((le_max_left ..).trans (le_finSup w none 0)),?_⟩
    · rintro (_|k)
      · exact (V.embeds_masks H v).read (base i)
      · exact V.read_masks H v ⟨i,k⟩
    intro P
    rcases le_or_gt ((M i).profile P) (max 0 ((N i).profile P)) with hl|hl
    · exact hl.trans (le_finSup w none P)
    obtain ⟨j,ok⟩ := q.hit i P hl
    exact ok.trans (le_finSup w (some j) P)
  have pay := Board.price hot cold cover hc eh ec V q.S H v
    (fun j => q.n j.1 j.2) (fun j => q.l j.1 j.2) (fun j => (N j.1).profile)
    (fun j => q.e j.1 j.2) (fun j => origin j.1) (fun j => U.read_masks N x j.1)
    (fun j => q.pos j.1 j.2) (fun j => q.neg j.1 j.2) (fun j => q.gap j.1 j.2)
    (fun j => q.low j.1 j.2) (fun j => q.key j.1 j.2)
  have cmp := (family_add C.hot U M x N x C.lh).trans (dom.trans pay)
  apply cancel_value (d:=bill N C.t)
  conv_rhs =>
    rw [add_right_comm]
    lhs
    rw [measured,add_assoc,←value_add,neg_add_cancel,value_zero,add_zero]
  exact cmp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
