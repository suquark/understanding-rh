module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Integration.Bill
public import RH.Geometry.Integration.Cancel
public import RH.Geometry.Integration.Upper
public import RH.Digits.Recovery.Lower.Budget
public import RH.Digits.Comparison.ApertureMass

@[expose] public noncomputable section
open ArcCost
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

def coord (i : Fin 2) : PL := ⟨fun P => P i, by
  convert IsPL.pair ⟨PiLp.single 2 i (1 : ℝ), 0⟩ using 1
  ext; simp [EuclideanSpace.inner_single_left]⟩

def divPL (f : PL) (r : ℝ) : PL := ⟨fun P => f P / r, by
  simp only [div_eq_inv_mul]
  exact f.isPL.smul r⁻¹⟩

/-- On any ray where the linear signal is nonpositive and P 0 = 0,
the shell may be empty. All other rays use the same normalization. -/
def rhoPL : PL :=
  divPL (|coord 0| ⊔ divPL (coord 1 - coord 0) (p.T + 2)) p.k

lemma rho_cap (P : Plane) (hn : ‖P‖ = 1) : rho p P ≤ 1 := by
  have bound (i : Fin 2) : |P i| ≤ 1 := (PiLp.norm_apply_le P i).trans hn.le
  have hk : (1:ℝ) ≤ p.k := by exact_mod_cast p.k_pos
  refine (div_le_iff₀ (kpos p)).mpr ?_
  rw [one_mul]
  exact (max_le (bound 0)
    ((div_le_iff₀ (by linarith [T_ge p] : 0 < p.T+2)).mpr
      (by linarith [T_ge p, (abs_le.mp (bound 0)).1, (abs_le.mp (bound 1)).2]))).trans hk

/-- The same radius controls the destination and the correction for the bill. -/
lemma shell_cap (P : Plane) :
    P 1 - P 0 ≤ (p.k:ℝ) * (p.T+2) * rho p P ∧
    major p P ≤ (p.k:ℝ) * (p.T+2) * rho p P := by
  let z := max |P 0| ((P 1 - P 0)/(p.T+2))
  have h0 : |P 0| ≤ z := le_max_left ..
  have h1 : P 1 - P 0 ≤ z*(p.T+2) :=
    (div_le_iff₀ (by linarith [T_ge p] : 0 < p.T+2)).mp (le_max_right ..)
  have peak : |p.c * P 0| ≤ z*(p.T+2) := by
    rw [abs_mul,abs_of_pos p.c_pos]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (c_le p)).trans h0).trans
      (le_mul_of_one_le_right ((abs_nonneg _).trans h0) (by linarith [T_ge p]))
  let y := max (P 1 - P 0 - wall p P) 0
  have raw : y ≤ |P 1 - P 0| :=
    max_le ((sub_le_self _ (wall_nonneg p)).trans (le_abs_self _)) (abs_nonneg _)
  have top : y ≤ z*(p.T+2) := max_le
    ((sub_le_self _ (wall_nonneg p)).trans h1) ((abs_nonneg _).trans peak)
  have eq : (p.k:ℝ)*(p.T+2)*rho p P = z*(p.T+2) := by
    change (p.k:ℝ)*(p.T+2)*(z/p.k) = _
    rw [mul_comm (p.k:ℝ),mul_assoc,mul_div_cancel₀ _ (kpos p).ne',mul_comm]
  rw [eq]
  refine ⟨h1, ?_⟩
  change y + max (|p.c * P 0| - |P 1 - P 0|) 0 ≤ _
  rw [add_max, add_zero]
  exact max_le (by linarith only [raw,peak]) top


lemma band_shape {f : Plane → ℝ} {v : ℝ} (a : Pieces f) (b : Has f v)
    (h : ∀ P, 0 ≤ f P) (l : ∀ r, 0 < r → ∀ P, f (r • P) = r * f P) :
    Annulus (rho p) f v :=
  ⟨Pieces.pl (rhoPL p),a,b,h,fun r hr => rho_smul p r hr.le,l,rho_cap p⟩

lemma major_pieces : Pieces (major p) := by
  let x := coord 0
  let y := coord 1
  exact Pieces.pl (((y - x - ((-p.W) • x ⊔ 0)) ⊔ 0) +
    ((|p.c • x| - |y - x|) ⊔ 0))

def direction : Plane → ℝ := aperture.indicator (fun P => P 0)

lemma gain_shape : Annulus (rho p) direction apertureMass := by
  apply band_shape (f:=direction) p aperture_angles apertureMass_circle
  · intro P
    exact Set.indicator_nonneg (fun _ h => h.1.le) _
  intro r hr P
  have eq : r • P ∈ aperture ↔ P ∈ aperture := by
    simp only [aperture, Set.mem_ofPred_eq, PiLp.smul_apply,smul_eq_mul,
      mul_pos_iff_of_pos_left hr, mul_left_comm (2:ℝ) r, mul_left_comm (3:ℝ) r,
      mul_le_mul_iff_right₀ hr]
  unfold direction Set.indicator
  simp only [eq,PiLp.smul_apply,smul_eq_mul]
  split <;> simp

lemma bill_pair : Pairing (bill p) (reclaim p) (p.c*p.B^4 + (p.T+2)) (p.c*q) (p.k:ℝ) := by
  have h := kpos p
  have := p.c_pos
  have := p.T_pos
  refine ⟨h,by positivity,by positivity,fun _ => bill_zero p,bill_nonneg p,bill_le p,?_,?_,?_⟩
  · intro r
    obtain ⟨u,hc⟩ := (bill_pieces p r).admits
    refine ⟨u,?_⟩
    simpa only [Has,point_mul r] using hc
  · intro r t x
    have u := (bill_lipschitz p).dist_le_mul (point r x) (point t x)
    rw [Real.dist_eq,dist_eq_norm,point_mul r,point_mul t,← sub_smul,norm_smul,
      point_one,mul_one,Real.norm_eq_abs] at u
    rw [point_mul r,point_mul t]
    exact u
  · intro r x
    have c : point (r/(p.k:ℝ)) (2*Real.pi-x) 0 = (p.k:ℝ)⁻¹ * point r x 0 := by
      simp [point,div_eq_inv_mul,mul_assoc]
    have d : point (r/(p.k:ℝ)) (2*Real.pi-x) 1 = (p.k:ℝ)⁻¹ * -point r x 1 := by
      simp [point,div_eq_inv_mul,mul_assoc]
    simp only [bill, seed, yWall, c, d, mul_max_of_nonneg _ _ h.le, mul_sub, mul_add, mul_zero,
      mul_inv_cancel_left₀ h.ne']
    rw [mul_left_comm (p.k : ℝ) (-p.T), mul_inv_cancel_left₀ h.ne',
      reclaim, baseline, div_eq_inv_mul, mul_comm p.c (p.k : ℝ), mul_assoc,
      neg_mul, sub_neg_eq_add, add_comm (-(p.T * _))]
    simp only [sub_eq_add_neg]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
