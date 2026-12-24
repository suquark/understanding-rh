-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Grading.FromGlobal
public import RH.Bounds.PrimePowers.Balance.SectorBill

/-! Use the global column on the original rows. Pulling it back only
changes the row index. Neither the coefficients nor the sites move. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily
open Window Bose.Paper
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)
  {Ω : Type*} {G : Filter Ω} (row : Ω → Unified.Row K) (proj : Filter.map row G = plus Z)

def along : Family G (trivAV K) (id : Plane → Plane) := by
  let F := column Z
  have go : Tendsto row G (plus Z) := proj.le
  exact
    { val := fun u => F.val (row u)
      width := Flat.width
      length := fun _ => dist
      geometry := .inl rfl
      exact := {
        mul := fun x y => go.eventually (F.exact.mul x y)
        kernel := fun h => go.eventually (F.exact.kernel h)
        sum := fun h _ hd => go.eventually (F.exact.sum h hd) }
      bounds := {
        nn := F.bounds.nn
        bounded := fun x => by
          obtain ⟨C,h⟩ := F.bounds.bounded x
          exact ⟨C,go.eventually h⟩
        scalar := fun x hx => go.eventually (F.bounds.scalar x hx)
        label := fun s A _ _ hs δ hd => go.eventually (F.bounds.label s A hs δ hd) }
      channelNear := fun x y A _ _ δ hd => go.eventually (F.channelNear x y A δ hd) }

theorem along_live {X : Type} [Finite X] (M : Layout Plane X) (T : X → K) (h : T ≠ 0) (u : Ω) :
    (along Z row proj).real M T u = (row u).H (ticket M T) := by
  rw [Family.on_live _ _ _ h]
  rfl

theorem returns (i : ℚ →+* K) (v : FinPlace ℚ) (t : ℝ) (L : Type) [Fintype L] :
    Returns Z i ((along Z row proj).readout (i.comp v.whole.subtype)
      t (trivAV_ultra K) (L:=L)) row proj t := by
  intro X _ T
  let A := (T.map (i.comp v.whole.subtype)).graded t
  change Costs G ((along Z row proj).grade A) (fun a u => A.reading a (row u)) 0
  refine Costs.of_le fun a => ⟨a, Eventually.of_forall fun u => ?_⟩
  change (column Z).grade A a (row u) ≤ _
  rw [grade,add_zero]

end Certified.RationalRead.LocalBound.FiniteDemand.TrivialFamily
end
