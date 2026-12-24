import RH.Digits.Multiplicity.WeightPaidRows

/-! On the strip the abscissa is positive. Outside the sector use the
difference of the two first pieces or of the two remainders. Inside,
subtract the two discarded pieces from the common input. -/
namespace UniformDigits.Weight
open OneFan (Point Small Strip Inside)
open scoped RealInnerProductSpace
open OneHold (Plane Seed)
open OneLine (Scale)
open OneCompute (Input)
variable {I K Ω R : Type*} [CommRing R]

namespace Paid
variable {D : OneBox.Layout} {a : D.layout.Fan}
  {d : TagStep.Rules R Point Ω D.m} {φ : (I → ℤ) →+* R}
  {q : ℤ} {H : PositiveRead.Rules K I q} {g : Plane H}
  {Z : ℝ} {x l r : I → ℤ}

private theorem positive {p : Point} (h : Strip D p) : 0 < p.1 := by
  have hc : 4 * D.layout.χ * D.box.p.i < D.box.ρ := D.layout.angular_slack
  have hp : 0 ≤ D.layout.χ := (one_div_pos.mpr (pow_pos D.layout.B_pos _)).le
  linarith only [(abs_le.mp h).1,hc,D.box.p.rho_small,
    mul_le_mul_of_nonneg_right D.box.p.degree hp]

theorem delta (seed : Seed g d φ) (hz : D.layout.H ≤ Z)
    (L : Chord g Z (BinaryChoice.lo a) x l) (U : Chord g Z (BinaryChoice.hi a) x r) :
    d.F (φ (l-r)) D.m (fun _ p => Strip D p → Inside a p) ∧
    d.F (φ (x-(l-r))) D.m (fun _ p => Strip D p → ¬Inside a p) := by
  have off {S : Point → Prop} {k : K} {v : I → ℤ}
      (held : g.held k v) (outside : OneHold.Outside H Z S k) :
      d.F (φ v) D.m (fun _ p => Strip D p → S p) :=
    d.weak (d.ordinary le_rfl (seed.outside (D.layout.H_pos.trans_le hz) held outside))
      fun _ _ h hs => h.resolve_left fun small => OneFan.away hs (small.mono D.layout.H_pos hz)
  have low := off L.low L.down
  have high := off U.high U.up
  have left := off L.high L.up
  have right := off U.low U.down
  have mid p (hs : Strip D p) := mul_le_mul_of_nonneg_right (BinaryChoice.sorted a) (positive hs).le
  constructor
  · have h₁ := OneLine.sub_tag low (d.weak right fun _ p h hs => (mid p hs).trans_lt (h hs))
    have h₂ := OneLine.sub_tag high (d.weak left fun _ p h hs => (h hs).trans_le (mid p hs))
    rw [show x-r-(x-l) = l-r by abel] at h₂
    exact d.meet h₁ h₂ fun _ _ h k hs => ⟨positive hs,h hs,k hs⟩
  · rw [show x-(l-r) = (x-l)+r by abel,map_add]
    exact d.add (d.weak left fun _ _ h hs k => k.2.1.not_gt (h hs))
      (d.weak right fun _ _ h hs k => k.2.2.not_gt (h hs))

end Paid

variable {v : Program.Params} {H : PositiveRead.Rules K I (v.q : ℤ)}
  {g : Plane H} {d : TagStep.Rules R Point Ω v.m} {φ : (I → ℤ) →+* R}
  {w : I → Input} {t : I → OneCompute.Fan} {lo hi : R}

theorem Holds.strip_of_band (u : Holds v g w t) (coeff : Paid.Coefficients u) (seed : Seed g d φ)
    (cut : OneFan.Horizontal (D := (Scale.ofInput v).D) d
      (φ (OneCompute.signal v w)) lo hi)
    (one : d.F (φ (OneCompute.signal v w)) 1
      (fun _ p => ¬ (Scale.ofInput v).D.box.Band p)) :
    d.F (φ (fun i => (Program.run v (w i) (t i)).z)) v.m
      (fun _ p => ¬ Strip (Scale.ofInput v).D p) := by
  let D := (Scale.ofInput v).D
  have main := d.weak (Paid.on_target u coeff seed cut one)
    (E := fun _ p => Strip D p → ¬ Inside u.fan p)
    (fun _ _ fail hs ha => fail (RowGrid.on_sector _ hs ha))
  have a := Paid.delta (D:=D) seed le_rfl u.lower u.upper
  have b := Paid.delta (D:=D) seed D.layout.H_le_Z u.final u.upperG
  have merge {x y : I → ℤ} {P : Ω → Point → Prop} (h : d.F (φ x) v.m P) (k : d.F (φ y) v.m P) :
      d.F (φ (OneLine.scale (Program.den v) x + y)) v.m P := by
    rw [map_add]
    exact d.add (OneLine.scale_tag _ h) k
  have keep := merge a.1 b.1
  have rest := OneLine.sub_tag main (merge a.2 b.2)
  let core := fun i => Program.den v * Program.f (t i) - Program.e v (w i) (t i)
  have same : ∀ {x : I → ℤ} {P : Ω → Point → Prop}, d.F (φ x) v.m P →
      (∀ i, x i = core i) → d.F (φ core) v.m P := by
    intro x P h he
    rwa [←funext he]
  have outside := same keep (by
    intro i
    simp only [core,OneLine.scale,Program.f,Program.e,Pi.sub_apply,Pi.add_apply]
    ring)
  have inside := same rest (by
    intro i
    simp only [core,OneLine.scale,Program.f,Program.e,Program.value,
      ite_eq_right (by decide : (1:ℕ) ≠ 0), Pi.sub_apply,Pi.add_apply]
    ring)
  have both := d.meet inside outside (G:=fun _ p => ¬ Strip D p)
    fun _ _ hu hv hs => hu hs (hv hs)
  have out := OneLine.scale_tag ((2 : ℤ)^(v.j - Program.expo v)) both
  have eq : (fun i => (Program.run v (w i) (t i)).z) =
      OneLine.scale ((2 : ℤ)^(v.j-Program.expo v)) core := by
    funext i
    change (2 : ℤ)^v.j * _ - 2^(v.j-Program.expo v)*_ =
      (2 : ℤ)^(v.j-Program.expo v) * (Program.den v * _ - _)
    rw [mul_sub,←mul_assoc,Program.den_scale]
  rw [eq]
  exact out

end UniformDigits.Weight
