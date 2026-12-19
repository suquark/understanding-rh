module
public import RH.Coefficients.Local.KToll
public import RH.Coefficients.Payments.SectorTicket
public import RH.Coefficients.Wires.FireExchange
import Mathlib.Tactic.Ring
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace LocalData.PanelPair
open Bose
variable {P H : AbsoluteValue K ℝ} {p : ℕ} [Fact p.Prime]
  {t : ℝ} {D : LocalData R K p} [CharZero K]
  (hot : Family G P (id : Plane → Plane)) (cold : Family G H (id : Plane → Plane))
  (ha : D.Scalar t P H) (hc : IsNonarchimedean H) (hi : ∀ i, H (D.φ i) ≤ 1)

/-- The same finite one-row price occurs on both sides. Only translation
    by a scalar is inverted, even if the sector families are unbounded. -/
private lemma remove (X Y U V : Panel G) {τ q h r c : ℝ}
    (lo : X + value G τ ≤ U + value G (h+r*h/c))
    (pair : U ≤ V + value G (h*q))
    (up : V ≤ Y + value G τ) :
    X ≤ Y + value G (h * (q+(1+r/c))) := by
  have e := lo.trans (add_le_add_left (pair.trans (add_le_add_left up _)) _)
  have eq : τ + h*q + (h + r*h/c) + -τ = h * (q+(1+r/c)) := by ring
  have d := add_le_add_left e (value G (-τ))
  simp only [add_assoc,←value_add,add_neg_cancel,value_zero,add_zero] at d
  rw [← eq]
  simpa only [add_assoc] using d

/-- A common translation of the two intercepts leaves the one-row price fixed. -/
private theorem toll_shift (A B : Pair) (w : ℝ) :
    toll (Score.shift w A) (Score.shift (-w) B).dual t = toll A B.dual t := by
  have eq : -(B.b + -w) - (A.b+w) = -B.b - A.b := by ring
  simp only [toll,Pair.dual,Score.shift_site,Score.shift_b,eq]

omit [CharZero K] [Fact p.Prime] in
private theorem charge_split (a : ℕ) (r : ℝ) (B : Pair) :
    Score.shift (r*D.allowance) (Score.shift (-(r * (a*D.beta))) B) =
      Score.shift (r*D.owe a) B := by
  unfold Score.shift
  simp only [owe]
  congr 1
  ring

variable (cover : hot.Covers cold (D.fraction t))
include ha hc hi cover

theorem pair : Comparison.PairStep (hot.comparison cold D ha hc cover (L:=L)) := by
  intro X _ T x y a A J B hx hy hA hJ hB same atMost gap w q e
  let W := w * D.atom false (x*y)
  let θ := D.fraction t
  have hθ : θ ≤ 1 := (D.fits ha.pos).2.1
  have left := cell hot ha.ultra ha.integral (w:=w) hx hy
    (hA 1 le_rfl) (hJ 1 le_rfl) (hB 1 le_rfl) ha.pos
  have right := cell cold hc hi (w:=w) hx hy
    (hA θ hθ) (hJ θ hθ) (hB θ hθ) ha.pos
  rw [Comparison.Gap,Comparison.cross_eq,Comparison.cross_eq] at e
  have f := left.le.trans (e.trans (add_le_add_left right.ge _))
  have sep (r : ℝ) :
      -(Score.shift (-(r * (a*D.beta))) B).b < (Score.shift (r * (a*D.beta)) A).b := by
    simp only [Score.shift_b]; linarith only [gap]
  have low := lower_dummy hot ha (T.atScale 1) W
    (J:=Score.shift (1*(a*D.beta)) J) (sep 1)
  have up := upper_dummy cold ha hc hi (T.atScale θ) W
    (J:=Score.shift (θ*(a*D.beta)) J) (B:=Score.shift (-(θ*(a*D.beta))) B) same
    (by simp only [Score.shift_b]; linarith only [atMost]) (sep θ)
  have eq := charge_split (D:=D) a 1 B
  rw [one_mul] at eq
  rw [toll_shift,eq,Score.shift_site,Score.shift_site,
    show (Score.shift (1*(a*D.beta)) A).b + (Score.shift (-(1*(a*D.beta))) B).b = A.b+B.b
      by simp only [Score.shift_b]; ring] at low
  rw [toll_shift,charge_split] at up
  exact remove _ _ _ _ low f up

theorem rules : Comparison.Operations (hot.comparison cold D ha hc cover (L:=L)) where
  lower := weight_lower hot D.φ ha.ultra ha.integral ha.pos L
  free := weight_free cold D.φ hc hi ha.pos L
  insert_hot := hot.insert_phase ha.ultra D ha.integral ha.pos
  insert_cold := cold.insert_phase hc D hi ha.pos
  pair := pair hot cold ha hc hi cover

end LocalData.PanelPair

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
