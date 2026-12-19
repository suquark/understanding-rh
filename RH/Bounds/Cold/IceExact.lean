module
public import RH.Bounds.Lower.DemandBasic
public import RH.Bounds.Demand.DemandArray
public import RH.Digits.Corrections.Expansion.Statement
public import RH.Digits.Recovery.Circuits.Realization
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open WireGeometry Cube NumberField
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
open Flat.Cap
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (b : Ice G k)

open Fan Birth Direct
variable {L : Type} [Field L] [Nonempty E] {Q h : ℝ}

theorem lower_exact (P : Pad L Q h) (x : E → 𝓞 L) (A B : Finset Plane)
    (V : View Plane E) :
    ∀ᶠ u in G, (Cell.hull (A ∪ B)).width * log (Nat.card P.G) ≤
      b.center (V.comap Prod.fst ⊔ splitView P x A B) u - b.center V u := by
  let f := fun e => P.red (x e)
  let s : Bool → Finset Plane := fun i => if i then A else B
  -- With total zero, either share determines the original letter.
  let Z := (⊥ : View Plane Unit).read (fun _ => (0 : P.G)) s
  let z : P.G → Shares Bool (fun _ : Unit => (0 : P.G)) :=
    fun a => ⟨(), fun i => if i then a else -a, by simp [finsum_eq_sum_of_fintype]⟩
  have lo : View.copies (A ∪ B) (id : P.G → P.G) ≤ Z.comap z := by
    intro p i j h hp
    rcases Finset.mem_union.mp hp with a | b
    · exact h.2.2 true a
    · exact neg_injective (h.2.2 false b)
  -- The second share is the residue of the integer difference.
  let U := V.comap Prod.fst ⊔ splitView P x A B
  let lift (v : Shares Bool f) : E × P.G := (v.base, v.part true)
  have back (v : Shares Bool f) : v.part false = P.red (x v.base - P.rep (v.part true)) := by
    rw [map_sub, P.red_rep, eq_sub_iff_add_eq]
    simpa [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm] using v.sum_part
  have hi : V.read f s ≤ (U.comap lift).center := by
    intro p i j h
    refine ⟨h.1.1, fun hp => congrArg Shares.part (h.2 hp), ?_⟩
    rintro (_|_) hp
    · change i.part false = j.part false
      rw [back,back]
      exact congrArg P.red (h.1.2.2 hp)
    · exact h.1.2.1 hp
  filter_upwards [b.center_copies_width P.G (A ∪ B), b.center_mono lo, b.center_comap_le Z z,
    b.maskCost_nonneg (b.freshCost_eq_value _) V f s,b.center_mono hi,b.center_comap_le U lift] with u d l a p h c
  rw [b.center_same] at h
  have fee : b.center Z u ≤ b.center (V.read f s) u - b.center V u := sub_nonneg.mp p
  exact ((d.ge.trans l).trans a).trans (fee.trans (sub_le_sub (h.trans c) le_rfl))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
