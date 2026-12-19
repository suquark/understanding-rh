module
public import RH.Bounds.PrimePowers.Sensors.CoreReplay

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
@[expose] public noncomputable section
variable {K L : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams} {n : ℕ}
  {s : Scale q P} {V : View Plane L} {S : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {ρ : ℝ} {v : FinPlace K}

/-- Retain one path on the starting table, a positive rational allowance,
and one tag for each output. No history occurs in this input. -/
structure Stock (s : Scale q P) (v : FinPlace K)
    (V : View Plane L) (S : Sensors (𝓞 K) L)
    (z : Fin n → L → 𝓞 K) (ρ : ℝ) (a : ℚ) where
  Y : Type
  U : Bose v.whole L Y
  e : Sensors.slot (S.map v.toWhole) → Y
  path : (base S V v).Path U e a
  tags : CoreTags s v z ρ U

theorem on_empty (h : JointWidth s V S z ρ)
    (hm : s.m < v.resPrime.val) {a : ℚ} (ha : 0 < a) :
    Nonempty (Stock s v V S z ρ a) := by
  obtain ⟨Y,U,e,p,t⟩ := h.2 [] v hm (show 0 < (a:ℝ) by exact_mod_cast ha)
  exact ⟨Y,U,e,p,t⟩

theorem Stock.use {a : ℚ} (b : Stock s v V S z ρ a) (shape₀ : Batch → Tent)
    (hist : Hist) {ε : ℝ} (large : a ≤ ε) :
    let T := install shape₀ z S hist
    ∃ (Y : Type) (U : Bose v.whole L Y) (e : _ → Y),
      ((T.map v.toWhole).bose V).Path U e ε ∧ CoreTags s v z ρ U := by
  obtain ⟨_,h⟩ := old_embeds shape₀ V S z v hist
  obtain ⟨Y,U,e,_,p,d⟩ := b.path.replay h
  refine ⟨Y,U,e,p.mono large,fun j => ?_⟩
  obtain ⟨f,tag,ok⟩ := b.tags j
  exact ⟨f,by simpa only [Signal.rename_C] using d.tag tag,ok⟩

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
