module
public import RH.Digits.Recovery.Splitting.Compose
public import RH.Digits.Recovery.Splitting.Binary
public import RH.Digits.Recovery.Signals.PulseInputs

/-! The digit pulse uses rational scale b. Its two programs take an
ordered input table and an integer at each label. The scale determines
all normals and tips. In the split over sectors, n is count b. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open Birth IntegerPad NumberField Resonance ExactSites

def directions (b : ℚ) (n : ℕ) : Route.Directions n := ⟨![1,0], ExactSites.normal b n⟩

def sectors (b : ℚ) (n : ℕ) (s : Finset Coord) : Program (Bin n → ℤ) :=
  (Route.full (directions b n)).run (b^5000) s

def halves (b : ℚ) : Program (ℤ × ℤ) :=
  IntegerPad.fork b ![0,1] (ExactSites.common b)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {q m : ℕ} {p : Params q} {b : ℚ}

theorem actual (e : (b:ℝ) = p.B) :
    count b = p.count ∧ (directions b p.count).Describes p.fan := by
  refine ⟨count_spec e,?_,normal_spec e⟩
  change point ![1,0] = _
  rw [point_pair]
  push_cast
  rfl

open scoped Classical

theorem sectors_ok (hm : widthCoordCost K ≤ m) (hc : (fieldCut K m:ℝ) ≤ p.W)
    (e : (b:ℝ) = p.B) (hn : p.count ≤ p.W)
    (S : State) (U : Cell) (s : Finset Coord) (hs : Cell.hull (s.image point) = U)
    (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h) (hi : h ≤ p.W)
    (wx : ∀ e, WidthLE (x e) h) (hx : S.center.HoldsOn U x) :
    Build S (1 / p.W) (fun T g (y : T.E → p.Bin → 𝓞 K) =>
      (∀ e, ∑ i, y e i = x (g e)) ∧
      (∀ i, T.center.HoldsOn ↑(U ⊔ Cell.hull ((p.fan.sides i).biUnion (tips p.W)))
        (fun e => y e i)) ∧
      ∀ e i, WidthLE (y e i) (h + 10000 * Real.log p.W ^ 2))
      (fun _ f y => Produces (sectors b p.count s)
        (fun e => chartIntegral K (x e)) f (fun e i => chartIntegral K (y e i))) := by
  have g : 10000 ≤ p.W := le_trans (by exact_mod_cast fieldCut_lower K m) hc
  have a : ((b^5000:ℚ):ℝ) = p.W := by
    rw [Rat.cast_pow,e]
    rfl
  exact fan_output g a (binary_keyed K hm _ hc ⟨_,a⟩)
    p.fan (directions b p.count) (actual e).2 hn S U s hs x h0 hi wx hx

theorem halves_ok (hm : widthCoordCost K ≤ m) (hc : (fieldCut K m:ℝ) ≤ p.B)
    (e : (b:ℝ) = p.B)
    (S : State) (x : S.E → 𝓞 K) {h : ℝ} (h0 : 0 ≤ h) (hi : h ≤ p.B^4)
    (wx : ∀ e, WidthLE (x e) h) (hx : S.center.HoldsOn p.Kcom x) :
    Build S (1 / p.B^160) (fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn p.Kup (fun e => (y e).1) ∧
      T.center.HoldsOn p.Kdown (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log p.B)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log p.B))
      (fun _ f y => Produces (halves b)
        (fun e => chartIntegral K (x e)) f
        (fun e => (chartIntegral K (y e).1,chartIntegral K (y e).2))) := by
  exact gap_output e (binary_keyed K hm _ hc ⟨_,e⟩) S p.Kcom (ExactSites.common b)
    (by rw [common_spec e]; rfl) x h0 hi wx hx

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
end
