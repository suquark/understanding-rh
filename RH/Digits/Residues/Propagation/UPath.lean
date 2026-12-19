module
public import RH.Digits.Residues.Propagation.UCeiling
public import RH.Geometry.Reflection.Probes.Future
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open PriceDescent.Window Filter Panel Bose.Paper
open scoped Classical
variable {q : ℕ} [Fact q.Prime] {E : Type} [Finite E] {Ω : Type*} {G : Filter Ω}
    (J : Ice G (ZMod q)) {t : ℝ}
variable {X Y α : Type} [hx : Finite X] [hy : Finite Y] [Finite α]
    {T : Bose (ZMod q) E X} {U : Bose (ZMod q) E Y} {e : X → Y}

/-- Additional masks go through an extension at their own dummy charge.
Compare the base and the requested masks on the same extension. -/
lemma carry {ε : ℝ} (path : T.Path U e ε) (ht : 0 < t) (M : α → Mask)
    (x : α → Signal (ZMod q) E X) {b : ℝ}
    (cap : measured (meter J t E) U M (fun i => Signal.rename e (x i)) t ≤
      (meter J t E).run U + value G b) :
    measured (meter J t E) T M x t ≤ (meter J t E).run T + value G (b+ε) := by
  let F := meter J t E
  have hi : ∀ {W : Type} [Finite W] (B : Bose (ZMod q) E W) (A : Mask)
      {z : Signal (ZMod q) E W} {g : PL}, B.Read z g → A.profile 0 < g 0 →
      F.run (B.mask A z) ≤ F.run B + value G (A.dummy t + quote t (A.profile - g)⁺) := by
    intro W _ B A z g hz h₀
    rw [value_add,←add_assoc]
    exact upper J B A hz h₀ ht
  have w := path_return F M (fun j : Empty => j.elim) x (fun j => j.elim) F
    path ht (downward J ht) hi (a := -bill M t) (b := b) (by rw [F.nil (α:=Empty)];exact cap)
  rw [F.nil (α:=Empty)] at w
  exact w
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Rows
end
