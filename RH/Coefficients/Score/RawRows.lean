module
public import RH.Coefficients.Score.RawSeries
public import RH.Coefficients.Phase.Phase
public import RH.Coefficients.Bose.Coeff
public import RH.Coefficients.Payments.SectorScalar

/-! The same Bose system at two sets of intercepts. A variable or tap of
displayed weight r gains the intercept r at the hot place, and θr at the
cold place. Weights may be negative. Site positions and entries do not move. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded
variable {R K L X Y I : Type} [CommRing R] [Field K]
variable {p : ℕ} {t : ℝ} {P H : AbsoluteValue K ℝ} {D : LocalData R K p}

namespace Score
def shift (c : ℝ) (B : Pair) : Pair := ⟨B.site,B.b + c⟩
@[simp] theorem shift_site (c : ℝ) (B : Pair) : (shift c B).site = B.site := rfl
@[simp] theorem shift_b (c : ℝ) (B : Pair) : (shift c B).b = B.b + c := rfl
@[simp] theorem shift_zero (B : Pair) : shift 0 B = B := by simp [shift]

def tilt (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ) (z : ℝ) : Bose R L X :=
  { T with row i := shift (z * ρ i) (T.row i), loc i := shift (z * γ i) (T.loc i) }

def payable (D : LocalData R K p) (P : AbsoluteValue K ℝ) (t : ℝ) (ρ : X → ℝ)
    (a : ℝ) (x : Signal R L X) : Prop :=
  ∀ l, Pays P (fun i => ρ i / t) (a/t) (D.image l x)

def debit (ρ : X → ℝ) (γ : I → ℝ) (t : ℝ) : Deg X I →+ ℝ where
  toFun d := cost (fun i => ρ i / t) d.1 - cost (fun i => γ i / t) d.2
  map_zero' := by simp
  map_add' d e := by simp; ring

theorem adjusted (r : X → Pair) (ρ : X → ℝ) (d : X →₀ ℕ) (t z : ℝ) :
    (d.sum fun i n => n*(shift (z*ρ i) (r i)).b) / t =
    (d.sum fun i n => n*(r i).b) / t + z * cost (fun i => ρ i / t) d := by
  simp only [Finsupp.sum,cost,shift_b,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    add_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tilt_score (T : Bose R L X) (ρ : X → ℝ) (γ : T.I → ℝ) (z : ℝ) (d : Deg X T.I) :
    (tilt T ρ γ z).score t d = T.score t d - z * debit ρ γ t d := by
  change ((d.2.sum fun i n => n*(shift (z*γ i) (T.loc i)).b)
    - d.1.sum fun i n => n*(shift (z*ρ i) (T.row i)).b) / t = _
  rw [sub_div,adjusted,adjusted]
  simp only [Bose.score,AddMonoidHom.coe_mk,ZeroHom.coe_mk,debit,sub_div]
  ring

variable {ρ : X → ℝ} {a b : ℝ} {x y : Signal R L X}
namespace payable
theorem add (hv : IsNonarchimedean P) (hx : payable D P t ρ a x) (hy : payable D P t ρ a y) :
    payable D P t ρ a (x+y) := fun l => by rw [map_add]; exact (hx l).add hv (hy l)

theorem mul (hv : IsNonarchimedean P) (hx : payable D P t ρ a x) (hy : payable D P t ρ b y) :
    payable D P t ρ (a+b) (x*y) := fun l => by rw [map_mul,add_div]; exact (hx l).mul hv (hy l)

theorem pow (hv : IsNonarchimedean P) (hx : payable D P t ρ a x) (n : ℕ) :
    payable D P t ρ (n*a) (x^n) := fun l => by
  rw [map_pow,mul_div_assoc]
  exact (hx l).pow hv n

theorem one (D : LocalData R K p) : payable D P t ρ 0 (1 : Signal R L X) := fun l => by
  rw [map_one,zero_div]
  exact Pays.one

theorem zero_rows (h : D.Scalar t P H) (x : Signal R L X) : payable D P t (fun _ => 0) 0 x := by
  intro l d
  rw [LocalData.image_apply,Signal.map_apply]
  rw [Bose.coe_map,MvPowerSeries.coeff_map]
  simpa [cost] using h.integral (MvPowerSeries.coeff d (x l : MvPowerSeries X R))

theorem powers {T : Bose R L X} {γ : T.I → ℝ} (hv : IsNonarchimedean P)
    (ht : ∀ i, payable D P t ρ (γ i) (T.tap i)) (d : T.I →₀ ℕ) (l : L) :
    Pays P (fun i => ρ i / t) (cost (fun i => γ i / t) d) (D.image l (T.powers d)) := by
  simp only [Bose.powers,Finsupp.prod,cost,Finsupp.sum,map_prod,map_pow]
  classical
  induction d.support using Finset.induction_on with
  | empty => simp; exact Pays.one
  | @insert x s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h]
    exact ((ht x l).pow hv _).mul hv ih
end payable
end Score
end OAI.NumberTheory.ExtendedRiemannHypothesis
