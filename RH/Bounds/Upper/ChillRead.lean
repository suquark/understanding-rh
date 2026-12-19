module
public import RH.Bounds.Upper.ChillChange
public import RH.Bounds.Upper.DemandQuote
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}

namespace Sheet
variable (b : Sheet K p)

open Replay.Thin

abbrev price (n : ℕ) (u : ℕ × Unified.Row K) (x : Live (ZMod p) Plane) : ℝ :=
  let r := (Live.exists_raw x).choose
  b.pay n r.lay (rep ∘ r.val) u

omit [Finite X] in include b in
lemma rep_ne {T : X → ZMod p} (nz : T ≠ 0) : rep ∘ T ≠ 0 :=
  b.lifted (by rwa [read_vec])

lemma price_of (n : ℕ) (u : ℕ × Unified.Row K) {T : X → ZMod p} (nz : T ≠ 0) :
    b.price n u (Live.of L T nz) = b.pay n L (rep ∘ T) u := by
  let x := Live.of L T nz
  let r := (Live.exists_raw x).choose
  obtain ⟨hr,eq⟩ := (Live.exists_raw x).choose_spec
  have e : r.obj = (Raw.of L T).obj := congrArg Subtype.val eq
  obtain ⟨k,iso,kh⟩|⟨a,_⟩ := Raw.obj_eq.mp e
  · change b.pay n r.lay (rep ∘ r.val) u = _
    rw [pay,pay,(b.heat n).on_live _ _ (faithful b.j (b.rep_ne hr)),
      (b.heat n).on_live _ _ (faithful b.j (b.rep_ne nz))]
    apply congrArg ((b.heat n).val u)
    apply Subtype.ext
    apply Raw.obj_eq.mpr
    exact .inl ⟨k,iso,fun i => congrArg b.j (congrArg rep (kh i))⟩
  exact (hr a).elim

lemma alongside {T : X → 𝓞 ℚ} {U : X → ZMod p} (nu : U ≠ 0)
    (eq : b.ρ ∘ T = U) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z,
      |b.price n u (Live.of L U nu) - b.pay n L T u| ≤ δ := by
  simp_rw [b.price_of]
  exact b.change L (by rwa [eq]) (by rw [read_vec,eq]) hd

def source := (atTop : Filter ℕ).bind (fun n =>
  (Probe.series b.Z).map (fun u => (n,u)))

abbrev measured (z : ℕ × ℕ × Unified.Row K) := b.price z.1 z.2

abbrev lock := Patch.closeRows b.source b.measured

private theorem outer {Ω : Type*} (G : Filter Ω) :
    Filter.map Prod.snd ((atTop : Filter ℕ).bind (fun n =>
      G.map (fun t => (n,t)))) = G := by
  apply Filter.ext
  intro s
  change (∀ᶠ z in (atTop : Filter ℕ).bind (fun n =>
      G.map (fun t => (n,t))), z.2 ∈ s) ↔ (∀ᶠ u in G, u ∈ s)
  simp only [eventually_bind,eventually_map]
  exact ⟨fun h => h.exists.choose_spec,fun h => Eventually.of_forall fun _ => h⟩

lemma recover : Filter.map (fun z => z.1.2.2) b.lock = plus b.Z := by
  have orig : Filter.map Prod.snd b.source = Probe.series b.Z := outer _
  change Filter.map (Prod.snd ∘ Prod.snd ∘ Prod.fst) b.lock = _
  rw [← Filter.map_map,← Filter.map_map,Patch.projection_eq,orig,Probe.forget]

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
