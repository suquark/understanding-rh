import RH.Digits.Depth.BinarySquare
import RH.Digits.Recovery.Depth.Supports

/-!
Relating the depth bounds of the selected square to the actual binary
probe algebra. A proof in γ units is read as one global proof of
D.Has at γ times the bound, on the plane of the original table.
-/

namespace UniformDigits.BinaryDepth

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare
noncomputable section

variable {E : Type} {n : ℕ} {V : View Plane E}

/-- The two inputs to the single-position price comparison. Each
conclusion names its own actual batch. Only the second gets a mask on z. -/
structure Certificates [Nonempty E] (V : View Plane E) (Y z b : E → Fin n → ZMod 2)
    (xProfile wave paidDepth : PL) (γ plus : ℝ) : Prop where
  free : ∀ i, (paperDepth V (singleBand Y xProfile)).Has
    ((paperDepth V (singleBand Y xProfile)).ι (fun e => z e i)) (γ • wave : PL)
  pay : ∀ i, (paperDepth V (singleBand Y xProfile ∪ singleBand z (plus • wave : PL))).Has
    ((paperDepth V (singleBand Y xProfile ∪ singleBand z (plus • wave : PL))).ι
      (fun e => b e i)) paidDepth

def point (P : Plane) : Point := (P 0,P 1)
def vec (P : Point) : Plane := !₂[P.1,P.2]

theorem vec_point (P : Plane) : vec (point P) = P := by
  ext i
  fin_cases i <;> rfl

def scaled (γ : ℝ) (f : Bound) (P : Plane) := γ * f (point P)

def rules (D : Depth 2 E) {γ : ℝ} (hγ : 0 ≤ γ) : Rules D.A where
  read x f := D.Has x (scaled γ f)
  zero := D.zero _
  centre x := (D.bottom x).mono fun _ => by simp [scaled]
  weaken hx h := hx.mono fun _ => mul_le_mul_of_nonneg_left (h _) hγ
  join hx hy := (hx.sup hy).mono fun P => by simp [scaled, mul_max_of_nonneg _ _ hγ]
  add hx hy := hx.add_same hy
  sub hx hy := hx.sub_same hy
  mul hx hy h := hx.mul hy fun U V => by
    unfold scaled
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h (point U) (point V)) hγ
  square {x f} hx := by
    have a := hx.pow 1
    rw [pow_one] at a
    refine a.mono ?_
    intro P
    simp only [scaled, Nat.cast_ofNat, pow_one]
    rw [show point ((2:ℝ)⁻¹ • P) = half (point P) by
      ext <;> simp [point, half, div_eq_inv_mul]]
    exact le_of_eq (by ring)

variable {D : Depth 2 E} {γ : ℝ} {hγ : 0 ≤ γ}

theorem held {K : Cell} {x : E → ZMod 2} (hs : D.Supports V)
    (h : V.center.HoldsOn K x) (hγ' : γ ≤ 1) :
    (rules D hγ).read (D.ι x) (fun P => K.support (vec P)) := by
  refine (hs h).mono ?_
  intro P
  rw [scaled, vec_point]
  exact mul_le_of_le_one_left (K.support_nonneg_apply _) hγ'

/-- Extending the batch preserves every previous formal split and all
its occurrences. Neither the polynomials nor the old batch are rebuilt. -/
theorem replay {X Y : Batch 2 E} (incl : X ⊆ Y) {k : ℕ} {x : Form 2 E}
    {f : Plane → ℝ} (h : Rule V X k x f) : Rule V Y k x f := by
  induction h with
  | request a => exact .request (incl a)
  | holds a => exact .holds a
  | zero f => exact .zero f
  | base x => exact .base x
  | indet s => exact .indet s
  | mono _ h ih => exact .mono ih h
  | sup _ _ hu hv => exact .sup hu hv
  | add _ _ hu hv => exact .add hu hv
  | smul _ c ih => exact .smul ih c
  | mul _ _ h hu hv => exact .mul hu hv h
  | pow _ i ih => exact .pow ih i
  | left s _ ih => exact .left s ih
  | right s _ ih => exact .right s ih

theorem keep [Nonempty E] {X Y : Batch 2 E} (incl : X ⊆ Y)
    (x : Form 2 E) (f : Bound) (h : (rules (paperDepth V X) hγ).read x f) :
    (rules (paperDepth V Y) hγ).read x f :=
  h.elim fun n a => ⟨n, replay incl a⟩

end
end UniformDigits.BinaryDepth
