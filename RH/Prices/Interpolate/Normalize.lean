module
public import RH.Prices.Interpolate.FreeRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter ShortFit
open scoped Classical Pointwise
noncomputable section

namespace Unfixed
variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {x : Obj K S}

/-- A common unit for every finite set of comparisons. The unit is
the tensor which distributes one binary label to all sites. -/
theorem normalized (hx : x ≠ 0) (V : Menu K S) (m : ℕ) (bad : ¬ Bought V m x) :
    ∃ G : Filter (Obj K S → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ q in G, q (coin K S) = 1 ∧
        ∀ y ∈ V, y ≠ 0 → (m:ℝ) * q y + 1 ≤ q x := by
  obtain ⟨F,live,law,_,bound⟩ := rows hx V m bad
  let c := coin K S
  let q (p : Obj K S → ℝ) (z : Obj K S) := p z / p c
  have norm : Sheet F q := by
    constructor
    · filter_upwards [law.zero] with p h
      exact (congrArg (· / p c) h).trans (zero_div _)
    · intro z
      filter_upwards [law.nonneg z,bound] with p h b
      exact div_nonneg h b.1.le
    · intro y z hy hz
      filter_upwards [law.mul hy hz] with p h
      exact (congrArg (· / p c) h).trans (add_div ..)
    · intro y W hy cert
      filter_upwards [law.tx hy cert,bound] with p h b
      obtain ⟨z,mem,le⟩ := h
      exact ⟨z,mem,div_le_div_of_nonneg_right le b.1.le⟩
  refine ⟨F.map q,(map_neBot_iff _).2 live,norm.mapped,eventually_map.mpr ?_⟩
  filter_upwards [bound] with p h
  refine ⟨div_self h.1.ne',fun y mem hy => ?_⟩
  have step := div_le_div_of_nonneg_right (h.2 y mem hy) h.1.le
  rwa [add_div,div_self h.1.ne',mul_div_assoc] at step

/-- Any finite consequence that rules out the one-unit deficit gives
the original tensor purchase. -/
theorem purchase (V : Menu K S) (m : ℕ)
    (good : ∀ G : Filter (Obj K S → ℝ), G.NeBot → Sheet G id →
      ∀ᶠ q in G, q (coin K S) = 1 → ∃ y ∈ V, y ≠ 0 ∧ q x < (m:ℝ) * q y + 1) :
    Bought V m x := by
  by_cases hx : x = 0
  · exact hx.symm ▸ Bought.zero V m
  by_contra bad
  obtain ⟨G,live,law,low⟩ := normalized hx V m bad
  obtain ⟨_,⟨one,gap⟩,upper⟩ := (low.and (good G live law)).exists
  obtain ⟨y,hy,ne,lt⟩ := upper one
  exact (gap y hy ne).not_gt lt

end Unfixed
