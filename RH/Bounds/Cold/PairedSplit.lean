module
public import RH.Bounds.Cold.PairedPositive
public import RH.Bounds.Cold.IceExact
import all RH.Digits.Recovery.Splitting.Binary
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

open Direct Fan Birth NumberField
variable {L : Type} [Field L] [Nonempty E]
  {Q h : ℝ} (P : Pad L Q h) (x : E → 𝓞 L) (A B : Finset Plane)

lemma split_charge (V : View Plane E) (q : 10000 ≤ Q)
    (U : Cell) (hu : U ≤ Cell.hull A) (hx : V.center.HoldsOn U x)
    (fit : ∀ e g, x e - P.rep g ∈ P.box)
    (cost : (U ⊔ Cell.hull B).width - U.width ≤ 8 * Q ^ 210)
    (defect : (Cell.hull A).width + (U ⊔ Cell.hull B).width - U.width -
      (Cell.hull (A ∪ B)).width ≤ 18 / Q ^ 190)
    :
    ∀ᶠ u in G, J.center (V.comap Prod.fst ⊔ splitView P x A B) u - J.center V u ≤
      (Cell.hull (A ∪ B)).width * log (Nat.card P.G) + 1/Q^160 := by
  let W := V.comap Prod.fst ⊔ splitView P x A B
  let c := (Cell.hull (A ∪ B)).width * log (Nat.card P.G) + 1/Q^160
  simp only [J.fixed_center]
  apply J.closed.le (f:=.sub (.var (liveCenter k W)) (.var (liveCenter k V))) (g:=.fixed c)
  intro δ hd
  have e := Direct.split_charge J.table P x A B V q U hu hx fit cost defect hd
  filter_upwards [eventually_map.mp e] with u cost
  rw [J.score_center,J.score_center,J.fixed_center,J.fixed_center] at cost
  exact cost

lemma split_read {ι M : Type} [Finite ι] [Nonempty ι] [AddCommGroup M] [Finite M]
    (V : View Plane E) (y : E → M) (s : ι → Finset Plane) :
    ∀ᶠ u in G, (Cell.hull (A ∪ B)).width * log (Nat.card P.G) ≤
      J.center ((V.comap Prod.fst ⊔ splitView P x A B).read (y ∘ Prod.fst) s) u -
        J.center (V.read y s) u := by
  let f : Shares ι y × P.G → Shares ι (y ∘ (Prod.fst : E × P.G → E)) :=
    fun z => ⟨(z.1.base,z.2),z.1.part,z.1.sum_part⟩
  let R := (V.comap Prod.fst ⊔ splitView P x A B).read (y ∘ Prod.fst) s
  have h : (V.read y s).comap Prod.fst ⊔ splitView P (x ∘ Shares.base) A B ≤ R.comap f :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩
  filter_upwards [J.lower_exact P (x ∘ Shares.base) A B (V.read y s),
      J.center_mono h,J.center_comap_le R f] with u l a b
  exact l.trans (sub_le_sub (a.trans b) le_rfl)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
