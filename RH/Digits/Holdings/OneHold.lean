import RH.Digits.Multiplicity.RowGrid
import RH.Digits.Multiplicity.OneLine
import RH.Digits.Correction.OneRead

/-!
The same integer split supplies the prime test and the read of the
correction. Only original holdings supply seeds. A read obtained by
copying is used solely in the recovery calculation.
-/

namespace UniformDigits.OneHold

open Polynomial Finset
open OneFan (Point Left Right Inside Small)
open OneLine (Scale)
noncomputable section

variable {I K R Ω : Type*} [CommRing R] {m n : ℕ} {q : ℤ}
variable {d : TagStep.Rules R Point Ω m} {φ : (I → ℤ) →+* R}
variable {H : PositiveRead.Rules K I q}
variable {s : Scale m q}

/-- Polytopes contain the origin. The holding relation refers to the
original sites of the integer assignment, before any copying. -/
structure Plane (H : PositiveRead.Rules K I q) where
  seg : Point → K
  project : ∀ v p, H.support (seg v) p = max (v.1*p.1 + v.2*p.2) 0
  nonneg : ∀ U p, 0 ≤ H.support U p
  held : K → (I → ℤ) → Prop
  read : ∀ {U x}, held U x → H.read U x

variable {g : Plane H}

theorem Plane.spoke (g : Plane H) (v : Point) :
    PositiveRead.Spoke (H.support (g.seg v)) := ⟨v, g.project v⟩

def radius (p : Point) : ℝ := max |p.1| |p.2|
private theorem radius_nn (p : Point) : 0 ≤ radius p := le_max_of_le_left (abs_nonneg _)
private theorem coordinates (p : Point) : |p.1| ≤ radius p ∧ |p.2| ≤ radius p :=
  ⟨le_max_left ..,le_max_right ..⟩

/-- The lower bound with Euclidean length implies this bound with the
larger absolute coordinate. The latter suffices for every use here. -/
def Outside (H : PositiveRead.Rules K I q) (Z : ℝ) (S : Point → Prop) (U : K) : Prop :=
  ∀ p, ¬ S p → Z * radius p ≤ H.support U p

/-- The separate one-order signal rule is needed once per bit. -/
def Seed (g : Plane H) (d : TagStep.Rules R Point Ω m) (φ : (I → ℤ) →+* R) : Prop :=
  ∀ {U x}, g.held U x → d.F (φ x) 0 (fun _ p => H.support U p ≤ 7/8)

theorem Seed.outside (seed : Seed g d φ) {Z : ℝ} {S : Point → Prop}
    {U : K} {x : I → ℤ} (hz : 0 < Z) (held : g.held U x)
    (off : Outside H Z S U) : d.F (φ x) 0 (fun _ p => Small Z p ∨ S p) := by
  refine d.weak (seed held) fun _ p hp => or_iff_not_imp_right.mpr fun hn => ?_
  have r : radius p ≤ 1 / Z := by
    rw [le_div_iff₀ hz, mul_comm]
    exact (off p hn).trans (hp.trans (by norm_num))
  exact ⟨(coordinates p).1.trans r, (coordinates p).2.trans r⟩

section Geometry
variable {D : OneBox.Layout} (a : D.layout.Fan)

/-- The two actual endpoints of Ψ and Gₙ, expressed in the original
plane before changing the vertical coordinate to ℓ. -/
def target (g : Plane H) : K := g.seg (-3*a.a/(a.b-a.a), 3/(a.b-a.a))

def tilted (g : Plane H) (c : ℝ) (n : ℕ) : K :=
  let t := RowGrid.angle D (n-1)
  let k := 3 / RowGrid.gap D
  g.seg (k*(c+t*a.a/(a.b-a.a)), -k*t/(a.b-a.a))

def dest (g : Plane H) : K := g.seg (1,0)

theorem target_support (g : Plane H) (p : Point) :
    H.support (target (D := D) a g) p = 3 * max (a.coord p).2 0 := by
  rw [target, g.project, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3), mul_zero]
  change max (-3*a.a/(a.b-a.a)*p.1 + 3/(a.b-a.a)*p.2) 0 = max (3 * Paired.right a.a a.b p.1 p.2) 0
  unfold Paired.right
  congr 1
  ring

theorem tilted_support (g : Plane H) (c : ℝ) (n : ℕ) (p : Point) :
    H.support (tilted (D := D) a g c n) p = 3 / RowGrid.gap D *
      max (c * p.1 - RowGrid.angle D (n-1) * (a.coord p).2) 0 := by
  have hδ := RowGrid.gap_pos D
  rw [tilted, g.project, mul_max_of_nonneg _ _ (div_nonneg (by norm_num) hδ.le), mul_zero]
  congr 1
  change _ = _ * (c * p.1 - _ * Paired.right a.a a.b p.1 p.2)
  unfold Paired.right
  dsimp only
  ring

/-- The coordinate bound follows from the same change of variables as
the strip test, applied at the reciprocal radius. -/
private theorem magnitude (p : Point) :
    |(a.coord p).2| ≤ 2 * D.layout.M ^ 2 * radius p := by
  obtain ⟨hu,hv⟩ := coordinates p
  rcases (radius_nn p).eq_or_lt with he | he
  · rw [← he, mul_zero]
    have h : p = 0 := Prod.ext (abs_nonpos_iff.mp (hu.trans he.ge))
      (abs_nonpos_iff.mp (hv.trans he.ge))
    rw [h, map_zero]; simp
  · have h := a.near (P := p) (inv_pos.mpr he)
      (by simpa using hu) (by simpa using hv)
    simpa using h.2

private theorem growth (D : OneBox.Layout) :
    16 * D.q * D.m * (1 + 6 * D.layout.M ^ 2) ≤ ((D.m : ℝ) * D.layout.M) ^ 40 ∧
    ((D.m : ℝ) * D.layout.M) ^ 40 ≤ D.layout.Z := by
  let k := (D.m : ℝ) * D.layout.M
  have B : D.B ≤ D.layout.M := le_self_pow₀ D.layout.B_one (by decide : 210 ≠ 0)
  have mM : D.layout.M ≤ k := le_mul_of_one_le_left D.layout.M_pos.le D.m_one
  have h16 := D.large.trans (B.trans mM)
  have h1 : 1 ≤ k := by linarith only [h16]
  have h0 := zero_le_one.trans h1
  have c : 16 * D.q * D.m ≤ k ^ 2 := by
    rw [mul_assoc, mul_comm D.q, sq]
    exact mul_le_mul h16 (mul_le_mul_of_nonneg_left (D.scale.trans B) D.m_pos.le)
      (mul_nonneg D.m_pos.le D.q_pos.le) h0
  have b : 1 + 6 * D.layout.M ^ 2 ≤ k ^ 3 := by
    rw [pow_succ k 2]
    linarith only [pow_le_pow_left₀ D.layout.M_pos.le mM 2,
      one_le_pow₀ (n := 2) h1, mul_le_mul_of_nonneg_left h16 (sq_nonneg k)]
  refine ⟨(mul_le_mul c b (by positivity) (sq_nonneg k)).trans ?_,
    pow_le_pow_right₀ h1 (by decide : 40 ≤ 60)⟩
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem target_bound (g : Plane H) (p : Point) :
    H.support (target (D := D) a g) p ≤ D.layout.Z * radius p := by
  rw [target_support]
  have e : 6 * D.layout.M ^ 2 ≤ D.layout.Z := by
    refine le_trans ?_ (growth D).1 |>.trans (growth D).2
    have c : 1 ≤ 16 * D.q * D.m :=
      one_le_mul_of_one_le_of_one_le (by linarith only [D.degree]) D.m_one
    exact le_trans (le_add_of_nonneg_left zero_le_one)
      (le_mul_of_one_le_left (by positivity) c)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3), mul_zero]
  exact max_le (by linarith only [magnitude a p, le_abs_self (a.coord p).2,
    mul_le_mul_of_nonneg_right e (radius_nn p)])
    (mul_nonneg D.layout.Z_pos.le (radius_nn _))

/-- On the left sector the aperture is at most one gap, so |ℓ| ≤ s.
Using s itself here avoids estimating a norm by the maximum input slope. -/
private theorem left_bound {p : Point} (h : Left a p) :
    -p.1 ≤ (a.coord p).2 ∧ (a.coord p).2 ≤ 0 := by
  change -p.1 ≤ Paired.right a.a a.b p.1 p.2 ∧ Paired.right a.a a.b p.1 p.2 ≤ 0
  have hδ : D.layout.box.δ ≤ 1 :=
    by linarith only [D.layout.box.narrow, D.layout.box.rho_small]
  have hw := a.bounds.widthA.trans
    (mul_le_of_le_one_left (sub_nonneg.mpr a.bounds.gap.le) hδ)
  rw [Paired.right, le_div_iff₀ (sub_pos.mpr a.bounds.gap)]
  exact ⟨by linarith only [h.2.1, mul_le_mul_of_nonneg_right hw h.1.le],
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2.2.le)
      (sub_nonneg.mpr a.bounds.gap.le)⟩

theorem left_target (g : Plane H) {U : K} (off : Outside H D.layout.Z (Left a) U) (p : Point) :
    H.support (target (D := D) a g) p ≤ H.support U p := by
  by_cases h : Left a p
  · rw [target_support, max_eq_right (left_bound a h).2, mul_zero]
    exact g.nonneg U _
  · exact (target_bound a g p).trans (off p h)

end Geometry

section Gates

variable (a : s.D.layout.Fan)

private theorem q_two (s : Scale m q) : 2 ≤ q := by exact_mod_cast s.degree
/-- The same estimate is used with N = |P| for all directions
and with N = s inside the left input sector. -/
private theorem tilted_le (g : Plane H) (c : ℝ) (hn : n ≤ s.r) {p : Point} {N : ℝ}
    (hN : 0 ≤ N) (hs : c * p.1 ≤ N) (hl : -(2 * s.D.layout.M^2 * N) ≤ (a.coord p).2) :
    H.support (tilted (D := s.D) a g c n) p ≤ ((s.D.m : ℝ) * s.D.layout.M) ^ 40 * N := by
  have hr : n-1 ≤ s.D.box.r := (Nat.sub_le n 1).trans hn
  have hc : 3 / RowGrid.gap s.D ≤ 16 * s.D.q * s.D.m := by
    refine (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
      (OneRead.gap_pos (q_two s) (by linarith only [s.D.box.p.rho_small])
        (s.digits.trans_le s.count.1)) (RowGrid.gap_ge s)).trans ?_
    exact OneRead.segment_bound (q_two s)
      (by linarith only [s.D.box.p.rho_small]) s.count.2.le
  have ht : 0 ≤ RowGrid.angle s.D (n-1) := by linarith only [RowGrid.gt s.D (n-1)]
  have hu : max (c * p.1 - RowGrid.angle s.D (n-1) * (a.coord p).2) 0 ≤
      (1 + 6 * s.D.layout.M^2) * N :=
    max_le (by
      linarith only [hs, mul_le_mul_of_nonneg_left hl ht, mul_nonneg (sq_nonneg s.D.layout.M) hN,
        mul_le_mul_of_nonneg_right (RowGrid.cap s.D hr)
          (show 0 ≤ 2 * s.D.layout.M^2 * N by positivity)]) (by positivity)
  rw [tilted_support _ g c]
  have h := mul_le_mul hc hu (le_max_right ..)
    (mul_nonneg (mul_nonneg (by norm_num) s.D.q_pos.le) s.D.m_pos.le)
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (growth s.D).1 hN)

theorem tilted_bound (g : Plane H) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hn : n ≤ s.r) (p : Point) :
    H.support (tilted (D := s.D) a g c n) p ≤ s.D.layout.Z * radius p := by
  have hs : c * p.1 ≤ radius p := (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (coordinates p).1) hc.1).trans
      (mul_le_of_le_one_left (radius_nn _) hc.2)
  exact (tilted_le (s := s) a g c hn (radius_nn _) hs (abs_le.mp (magnitude a p)).1).trans
    (mul_le_mul_of_nonneg_right (growth s.D).2 (radius_nn _))

end Gates

end
end UniformDigits.OneHold
