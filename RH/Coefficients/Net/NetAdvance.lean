module
public import RH.Coefficients.Net.NetBoard
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}
variable {C : Tables G R K L p}
namespace Board
variable {B : Board C S X} {V : Board C S Y} {W : Board C S Z}
variable {i : X → Y} {j : Y → Z}

def ask (B : Board C S X) [Finite X] {ι : Type} [Finite ι]
    (M : ι → Mask) (x : ι → Signal R L I) :=
  C.hot.run (B.high.masks M (fun j => Signal.rename B.inc (x j)))

structure More (B : Board C S X) (V : Board C S Y) (i : X → Y)
    [Finite X] [Finite Y] : Prop where
  degrees : ∀ k, V.W.ρ (i k) = B.W.ρ k
  old : V.j = i ∘ B.j
  high : B.high.Embeds V.high (Sum.map i id)
  low : B.low.Embeds V.low (Sum.map i id)
  price : ∃ r : ℝ, (∀ {ι : Type} [Finite ι] (M : ι → Mask) (x : ι → Signal R L I),
       B.ask M x + value G r ≤ V.ask M x) ∧
    C.cold.run V.low ≤ C.cold.run B.low + value G r

variable [Finite X] [Finite Y] [Finite Z]
namespace More

theorem refl (B : Board C S X) : More B B id := by
  refine ⟨fun _ => rfl,rfl,?_,?_,0,?_,?_⟩
  · convert Embeds.refl B.high using 1
    funext x
    cases x <;> rfl
  · convert Embeds.refl B.low using 1
    funext x
    cases x <;> rfl
  · simp
  · simp

theorem trans (h : More B V i) (k : More V W j) : More B W (j ∘ i) := by
  obtain ⟨a,ha,ca⟩ := h.price
  obtain ⟨b,hb,cb⟩ := k.price
  refine ⟨fun l => (k.degrees _).trans (h.degrees _), by rw [k.old,h.old]; rfl,?_,?_,a+b,?_,?_⟩
  · convert h.high.trans k.high using 1
    funext x
    cases x <;> rfl
  · convert h.low.trans k.low using 1
    funext x
    cases x <;> rfl
  · intro ι _ M x
    rw [value_add,←add_assoc]
    exact (add_le_add_left (ha M x) _).trans (hb M x)
  · rw [value_add,←add_assoc]
    exact cb.trans (add_le_add_left ca _)

end More

theorem Bound.rename {x : Signal R L I} {q : Signal R L X} {a ε : ℝ} {f : PL}
    (hx : B.Bound x q a f ε) (h : More B V i) :
    V.Bound x (Signal.rename i q) a f ε := by
  refine ⟨hx.charge.rename C.hs.ultra h.degrees,?_,?_⟩
  · simpa only [shadow, inc,h.old,map_sub,Signal.rename_rename] using! hx.hot.rename h.high
  · simpa only [shadow, inc,h.old,map_sub,Signal.rename_rename] using! hx.cold.rename h.low

end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
