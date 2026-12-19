module
public import RH.Coefficients.Score.Weighted

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {B : Type} [Field B] {p : ℕ} {D : LocalData R B p} {t : ℝ}

open Score
namespace Comparison
variable (J : Comparison G D t L)
    {X Y : Type} {T : J.Space X} {U : J.Space Y} {e : X → Y}
    {w v : BoseWeight B L X} {a b : ℝ}

def Integral (T : J.Space X) (w : BoseWeight B L X) : Prop :=
  ∀ l, Pays J.P (fun i => T.ρ i / t) 0 (w l)

theorem integral_one (T : J.Space X) : J.Integral T (1 : BoseWeight B L X) := fun _ => Pays.one

variable {J}
theorem Integral.mul (hw : J.Integral T w) (hv : J.Integral T v) : J.Integral T (w*v) :=
  fun l => by simpa only [zero_add,Pi.mul_apply] using (hw l).mul J.scalar.ultra (hv l)

variable [Finite X]
theorem Integral.rename (hw : J.Integral T w) (he : T.Into U e) :
    J.Integral U (BoseWeight.rename e w) :=
  fun l => by
    rw [BoseWeight.rename_apply]
    exact (hw l).rename J.scalar.ultra (fun i => by rw [he.deg])

variable (J)
/-- A fee is measured in units D.c / sqrt t. -/
def Gap (T : J.Space X) (w : BoseWeight B L X) (a : ℝ) : Prop :=
  J.hot.run (T.atScale 1) w ≤ J.cold.run (T.atScale (D.fraction t)) w + value G (D.unitCost t * a)

/-- The same budget works after renaming, adjoining new rows or taps,
and multiplying by any integral weight. -/
def Stable (T : J.Space X) (w : BoseWeight B L X) (a : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : J.Space Y⦄ ⦃e : X → Y⦄, T.Into U e →
    ∀ ⦃v : BoseWeight B L Y⦄, J.Integral U v → J.Gap U (BoseWeight.rename e w * v) a

/-- This weight costs b on any background that already has a budget. -/
def Paid (T : J.Space X) (w : BoseWeight B L X) (b : ℝ) : Prop :=
  ∀ ⦃r : BoseWeight B L X⦄ ⦃a : ℝ⦄, J.Stable T r a → J.Gap T (r*w) (a+b)

def Prepaid (T : J.Space X) (w : BoseWeight B L X) (b : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : J.Space Y⦄ ⦃e : X → Y⦄, T.Into U e →
    J.Paid U (BoseWeight.rename e w) b

variable {J}
theorem Integral.stable (hw : J.Integral T w) : J.Stable T w 0 := by
  intro Y _ U e he v hv
  simpa only [Gap,mul_zero,value_zero,add_zero] using
    J.terminal U _ ((hw.rename he).mul hv)

theorem Stable.base (h : J.Stable T w a) : J.Gap T w a := by
  simpa using h (.refl T) (J.integral_one _)

theorem Integral.free (hw : J.Integral T w) : J.Paid T w 0 := by
  intro r a h
  simpa using h (.refl T) hw

theorem Stable.rename [Finite Y] (h : J.Stable T w a) (he : T.Into U e) :
    J.Stable U (BoseWeight.rename e w) a := by
  intro _ _ _ d hd v hv
  rw [BoseWeight.rename_rename]
  exact h (he.trans hd) hv

theorem Stable.integral (h : J.Stable T w a) (hv : J.Integral T v) :
    J.Stable T (w*v) a := by
  intro _ _ _ d hd u hu
  rw [map_mul,mul_assoc]
  exact h hd ((hv.rename hd).mul hu)

theorem Prepaid.base (h : J.Prepaid T w a) : J.Paid T w a := by
  simpa using h (.refl T)

theorem Prepaid.rename [Finite Y] (h : J.Prepaid T w a) (he : T.Into U e) :
    J.Prepaid U (BoseWeight.rename e w) a := by
  intro _ _ _ d hd
  rw [BoseWeight.rename_rename]
  exact h (he.trans hd)

/-- In a product the background for the last factor can still contain
an arbitrary integral multiplier. Move it across the other factor. -/
theorem Stable.mul (h : J.Stable T w a) (hv : J.Prepaid T v b) :
    J.Stable T (w*v) (a+b) := by
  intro _ _ _ d hd u hu
  rw [map_mul,mul_right_comm]
  exact hv hd ((h.rename hd).integral hu)

theorem Paid.mul (h : J.Paid T w a) (hv : J.Prepaid T v b) :
    J.Paid T (w*v) (a+b) := by
  intro r q hr
  rw [mul_comm w v,←mul_assoc,add_comm a b,←add_assoc]
  exact h (hr.mul hv)

theorem Prepaid.mul (h : J.Prepaid T w a) (hv : J.Prepaid T v b) :
    J.Prepaid T (w*v) (a+b) := by
  intro _ _ _ d hd
  rw [map_mul]
  exact (h hd).mul (hv.rename hd)

theorem Prepaid.prod {ι : Type*} {s : Finset ι} {z : ι → BoseWeight B L X} {d : ι → ℝ}
    (hi : ∀ i ∈ s, J.Prepaid T (z i) (d i)) :
    J.Prepaid T (∏ i ∈ s, z i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ U e _
    rw [Finset.prod_empty,map_one,Finset.sum_empty]
    exact (J.integral_one _).free
  | @insert _ _ ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    rw [Finset.forall_mem_insert] at hi
    exact hi.1.mul (ih hi.2)

theorem Paid.prepend [Finite Y] {u : BoseWeight B L Y} (h : J.Paid U u a)
    (he : T.Into U e)
    (step : ∀ (r : BoseWeight B L X) {q : ℝ},
      J.Gap U (BoseWeight.rename e r * u) q → J.Gap T (r*w) (q+b)) :
    J.Paid T w (a+b) := by
  intro r q hr
  rw [←add_assoc]
  exact step r (h (hr.rename he))

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
