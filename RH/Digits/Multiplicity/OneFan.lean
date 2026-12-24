-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Multiplicity.OneTag
import RH.Digits.Multiplicity.OneBox

/-!
The last fan of the fixed-degree construction. One common deduction
works on the full horizontal strip. Coordinates in the conclusion are
the original coordinates (s,r'), before the additive change to (s,ℓ).
-/

namespace UniformDigits.OneFan

open Polynomial Finset
open TagStep (Rules)
noncomputable section

variable {R P Q Ω ι : Type*} [CommRing R] [AddCommMonoid P] [AddCommMonoid Q]
variable {m h n v : ℕ}

/-- Introduce a family of test points α without making any new cut.
A bound in these rules is witnessed by a single old deduction whose
failure set satisfies the displayed condition for every test point.
This is a change of the upper bound used in the proof. It does not
take any infinite intersection of deductions. -/
def simultaneous (d : Rules R P Ω m) (φ : P →+ Q) (α : Type*) :
    Rules R Q (Ω × α) m where
  F x j D := d.F x j (fun t p => ∀ a, D (t,a) (φ p))
  zero hm := d.zero hm
  ordinary hm hx := d.ordinary hm hx
  add hx hy := d.add hx hy
  neg hx := d.neg hx
  lower hi hj hx := d.lower hi hj hx
  weak hx he := d.weak hx fun t p hu a => he (t,a) (φ p) (hu a)
  meet hx hy he := d.meet hx hy fun t p hu hv a => he (t,a) (φ p) (hu a) (hv a)
  coarse hx hy he := d.coarse hx hy fun t u v hu hv a => by
    rw [_root_.map_add]
    exact he (t,a) _ _ (hu a) (hv a)
  sharp hi hk hm hx hy hx' hy' he := d.sharp hi hk hm hx hy hx' hy' fun t u v hu hv e a => by
    rw [_root_.map_add]
    apply he (t,a) _ _ (hu a) (hv a)
    exact e.imp (fun u => u a) (fun v => v a)

theorem sum_mem {d : Rules R P Ω m} {D : Ω → P → Prop} {s : Finset ι} {f : ι → R}
    {j : ℕ} (hj : j ≤ m) (hf : ∀ i ∈ s, d.F (f i) j D) : d.F (∑ i ∈ s, f i) j D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (d.zero (D := D) hj)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact d.add (hf _ (mem_insert_self _ _)) (ih fun k hk => hf _ (mem_insert_of_mem hk))

abbrev Point := ℝ × ℝ

def Small (H : ℝ) (p : Point) : Prop := |p.1| ≤ 1 / H ∧ |p.2| ≤ 1 / H

theorem Small.mono {H Z : ℝ} {p : Point} (h : Small Z p) (hH : 0 < H) (hZ : H ≤ Z) :
    Small H p :=
  ⟨h.1.trans (one_div_le_one_div_of_le hH hZ), h.2.trans (one_div_le_one_div_of_le hH hZ)⟩

variable {d : Rules R Point Ω m} {Z : ℝ} {S : Point → Prop} {x y : R}

variable {D : OneBox.Layout} {a : D.layout.Fan}

def Strip (D : OneBox.Layout) (p : Point) : Prop := |p.1 - 1| ≤ D.layout.χ

def Left (a : D.layout.Fan) (p : Point) : Prop :=
  0 < p.1 ∧ a.a₀ * p.1 < p.2 ∧ p.2 < a.a * p.1

def Right (a : D.layout.Fan) (p : Point) : Prop :=
  0 < p.1 ∧ a.b * p.1 < p.2 ∧ p.2 < a.b₁ * p.1

/-- Open sector of the output fan, in the original coordinates. -/
def Inside (a : D.layout.Fan) (p : Point) : Prop :=
  0 < p.1 ∧ a.slope D.lowerFrac * p.1 < p.2 ∧ p.2 < a.slope D.upperFrac * p.1

theorem away {p : Point} (hs : Strip D p) : ¬ Small D.layout.H p := by
  intro h
  have hh : 1 / D.layout.H ≤ D.layout.χ :=
    one_div_le_one_div_of_le (pow_pos D.layout.B_pos _)
      (pow_le_pow_right₀ D.layout.B_one (by decide : 12 ≤ 5000))
  have hc : 4 * D.layout.χ * D.box.p.i < D.box.ρ := D.layout.angular_slack
  have hp : 0 ≤ D.layout.χ := (one_div_pos.mpr D.layout.H_pos).le.trans hh
  linarith only [hh, (abs_le.mp h.1).2, (abs_le.mp hs).1, hc, D.box.p.rho_small,
    mul_le_mul_of_nonneg_right D.box.p.degree hp]

theorem left_step {p : Point} (ha : Small D.layout.Z p ∨ Left a p) : D.box.Step (a.coord p) := by
  rcases ha with hs | ⟨h₀,h₁,h₂⟩
  · exact D.layout.near_step (a.near D.layout.Z_pos hs.1 hs.2)
  · exact a.left_step h₀.le h₁.le h₂.le

theorem right_step {p : Point} (ha : Small D.layout.H p ∨ Right a p) :
    D.layout.Near D.layout.H (a.coord p) ∨ D.box.Right (a.coord p) := by
  rcases ha with hs | ⟨h₀,h₁,h₂⟩
  · exact .inl (a.near D.layout.H_pos hs.1 hs.2)
  · exact .inr (a.right_sector h₀.le h₁.le h₂.le)

variable {d : Rules R Point Ω D.m} {Γ : ℤ} {xp yp bit A lo hi : R} {c z : ℕ → R[X]}

/-- The two pieces in the horizontal cut are common to all tests,
and are allowed to contain the formal cut variable. -/
structure Horizontal (d : Rules R Point Ω D.m) (L lo hi : R) : Prop where
  sum : L = lo + hi
  take : ∀ {j E}, d.F L j E →
    d.F lo j (fun t p => E t p ∧ p.1 ≤ D.box.ξ) ∧
    d.F hi j (fun t p => E t p ∧ D.box.ξ ≤ p.1)

theorem away_third {p : Point} (hp : 1/3 < p.2) : ¬ D.layout.Near D.layout.H p := by
  intro hn
  linarith only [hp, D.near_bound hn, abs_nonneg p.1, le_abs_self p.2, D.box.p.rho_small]

def strength (D : OneBox.Layout) (v : ℕ) : ℝ :=
  if v = 0 then D.layout.H else D.layout.Z

theorem strength_ge (D : OneBox.Layout) (v : ℕ) : D.layout.H ≤ strength D v := by
  unfold strength
  split
  · exact le_rfl
  · exact D.layout.H_le_Z

end
end UniformDigits.OneFan
