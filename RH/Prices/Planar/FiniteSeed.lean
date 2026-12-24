module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Planar.FinitePlacement
public import RH.Prices.Interpolate.Corners
public import RH.Prices.Derivation.TrialRows
public import RH.Geometry.Reflection.Separation.StickCross
public import RH.Prices.Supply.Supply

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry CatLocal.Approx
open Filter ShortFit Unfixed GridApprox
open scoped Classical
noncomputable section

namespace FiniteRoutes.MetricGrid

/-- On each of the finitely many maps of the sites into the grid, request
the implication from accurate edges to a complete trial. The row can
then choose its own map without changing any of these requests. -/
theorem seed {K : Type} {Ω : Type*} [Field K] {F : Filter Ω} [F.NeBot]
    {d : Ω → Distance V} {g : ℝ} (chart : MetricGrid F d) (hg : 0 < g)
    (wide : ∀ᶠ p in F, Wide (d p) g)
    (can : ∀ (I : Type) [Fintype I] (f : I → V) (P : Distance I → Prop),
      (∀ G : Filter (Obj K I → ℝ), G.NeBot → Sheet G id → ∀ᶠ p in G, P (distTable p)) →
        ∀ᶠ p in F, P ((d p).pull f)) : (ShortFit.allowedKit K).Seed := by
  intro I _ _ u ε he m t x valid
  obtain ⟨N,s,_,_,fit⟩ := chart.place hg wide u (show 0 < (ε:ℝ) by exact_mod_cast he)
  let P (D : Distance I) :=
    (∀ i j, |(N:ℝ) * D i j - dist (position (u i)) (position (u j))| ≤ (ε:ℝ)) →
      ∃ y, t.close u ε y
  have request (G : Filter (Obj K I → ℝ)) (live : G.NeBot) (law : Sheet G id) :
      ∀ᶠ p in G, P (distTable p) := by
    let face : ShortFit.Face K I := ⟨G,live,law⟩
    obtain ⟨_,_,_,read⟩ := face.allowed_row.read valid (Nat.cast_nonneg N) u ε
    exact read.mono fun _ pass edge => ⟨_,pass edge⟩
  have all_maps : ∀ᶠ p in F, ∀ f : I → ↥s, P ((d p).pull (fun i => f i)) :=
    eventually_all.mpr fun f => can I (fun i => f i) P request
  obtain ⟨_,ok,f,edge⟩ := (all_maps.and fit).exists
  exact ok f edge

end FiniteRoutes.MetricGrid
