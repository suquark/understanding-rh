module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Geometry.Integration.Slope
public import RH.Geometry.Approximation.Hinge
public import RH.Geometry.Approximation.FinSup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
namespace FinitePlane

def Signed (J : PL) : Prop :=
  ∃ p n : PL, IsSum p ∧ IsSum n ∧ J = p - n

lemma Signed.basic {p : PL} (hp : IsSum p) : Signed p :=
  ⟨p, 0, hp, .zero, (sub_zero _).symm⟩

lemma Signed.add {J K : PL} (h : Signed J) (g : Signed K) : Signed (J + K) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨c,d,hc,hd,rfl⟩ := g
  exact ⟨_,_,ha.add hc,hb.add hd,by abel⟩

lemma Signed.neg {J : PL} (h : Signed J) : Signed (-J) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨_,_,hb,ha,neg_sub ..⟩

lemma Signed.mul {J : PL} (h : Signed J) (c : ℝ) : Signed (c • J) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rcases le_total 0 c with hc|hc
  · exact ⟨_,_,ha.smul hc,hb.smul hc, smul_sub ..⟩
  · exact ⟨_,_,hb.smul (neg_nonneg.mpr hc),ha.smul (neg_nonneg.mpr hc),
      by rw [smul_sub, neg_smul, neg_smul]; abel⟩

/-- On the positive half line use the slope at the left endpoint of each cell.
The zeroth slope is zero. All later changes use strictly positive thresholds. -/
structure Smooth (h g : ℝ → ℝ) : Prop where
  start : h 0 = 0
  flat : g 0 = 0
  deriv : ∀ x, HasDerivAt h (g x) x
  lip : ∀ x y, |g x - g y| ≤ |x-y|
  bound : ∀ x, |g x| ≤ 2

variable {h g : ℝ → ℝ}

lemma Smooth.inc (d : Smooth h g) {a x : ℝ} (ha : a ≤ x) :
    |h x - h a| ≤ 2*(x-a) ∧ |h x - h a - g a * (x-a)| ≤ (x-a)*(x-a) := by
  refine ⟨SegmentEstimate.both ha (fun u _ => d.deriv u) (fun u _ => d.bound u), ?_⟩
  have v := SegmentEstimate.both ha (f := fun y => h y - g a * (y-a))
    (g := fun y => g y - g a) (k := x-a)
    (fun u _ => by
      simpa only [mul_one] using! (d.deriv u).sub
        (((hasDerivAt_id' u).sub_const a).const_mul (g a)))
    (fun u hu => (d.lip u a).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith only [hu.2]))
  simp only [sub_self, mul_zero, sub_zero] at v
  rw [sub_right_comm (h x)]
  exact v

lemma Smooth.cells (d : Smooth h g) (v : Plane) {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∃ J : PL, Signed J ∧ (∀ P, ⟪v,P⟫ ≤ δ → J P = 0) ∧
      ∀ P, let z := min (⟪v,P⟫)⁺ (n*δ)
           |h z - J P| ≤ δ * z := by
  induction n with
  | zero =>
    refine ⟨0, Signed.basic .zero, fun _ _ => rfl, fun P => ?_⟩
    simp [d.start]
  | succ n ih =>
    obtain ⟨J,hJ,h0,he⟩ := ih
    let a := (n:ℝ)*δ
    have ha : 0 ≤ a := by unfold a; positivity
    have ramp (u : ℝ) (hu : 0 < u) : Signed (Pair.mk v (-u)).pl⁺ :=
      Signed.basic (.hinge (neg_neg_of_pos hu))
    have cell : ∃ K : PL, Signed K ∧ (∀ P, ⟪v,P⟫ ≤ δ → K P = 0) ∧
        ∀ P, K P = g a * ((⟪v,P⟫ - a)⁺ - (⟪v,P⟫ - (a+δ))⁺) := by
      by_cases hz : n = 0
      · refine ⟨0,Signed.basic .zero,fun _ _ => rfl,fun P => ?_⟩
        simp [a,hz,d.flat]
      have hda : δ ≤ a := by
        have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        unfold a; nlinarith
      refine ⟨_, ((ramp a (by linarith)).add (ramp (a+δ) (by linarith)).neg).mul (g a),
        fun P hx => ?_,fun P => ?_⟩
      · change g a * ((⟪v,P⟫ + -a)⁺ + -(⟪v,P⟫ + -(a+δ))⁺) = 0
        rw [posPart_eq_zero.mpr (by linarith), posPart_eq_zero.mpr (by linarith)]
        ring
      · simp [sub_eq_add_neg, posPart_def,mul_add]
    obtain ⟨K,hK,hK0,hKp⟩ := cell
    refine ⟨_, hJ.add hK,fun P hp => by simp [h0 P hp,hK0 P hp],fun P => ?_⟩
    have hi := he P
    dsimp only at hi ⊢
    rw [PL.add_apply,hKp,Nat.cast_succ,add_mul,one_mul]
    change |h (min (⟪v,P⟫)⁺ a) - J P| ≤ δ * min (⟪v,P⟫)⁺ a at hi
    by_cases hpa : ⟪v,P⟫ ≤ a
    · have hl : (⟪v,P⟫)⁺ ≤ a := sup_le hpa ha
      rw [min_eq_left hl] at hi
      rw [min_eq_left (show (⟪v,P⟫)⁺ ≤ a+δ by linarith),
        posPart_eq_zero.mpr (sub_nonpos.mpr hpa),
        posPart_eq_zero.mpr (sub_nonpos.mpr (show ⟪v,P⟫ ≤ a+δ by linarith))]
      simpa using hi
    have hx : a ≤ ⟪v,P⟫ := (not_le.mp hpa).le
    rw [min_eq_right (hx.trans (le_posPart _))] at hi
    rw [posPart_of_nonneg (ha.trans hx),posPart_of_nonneg (sub_nonneg.mpr hx)]
    let z := min ⟪v,P⟫ (a+δ)
    have hza : a ≤ z := le_min hx (by linarith)
    have hzd : z ≤ a+δ := min_le_right ..
    have hz : ⟪v,P⟫ - a - (⟪v,P⟫ - (a+δ))⁺ = z-a := by
      rcases le_total ⟪v,P⟫ (a+δ) with hh|hh
      · rw [posPart_eq_zero.mpr (sub_nonpos.mpr hh)];simp [z,min_eq_left hh]
      · rw [posPart_of_nonneg (sub_nonneg.mpr hh)]; unfold z; rw [min_eq_right hh];ring
    rw [hz]
    have h1 := (d.inc hza).2
    have h2 : (z-a)*(z-a) ≤ δ*(z-a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    change |h z - (J P + g a * (z-a))| ≤ δ * z
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp hi).1,(abs_le.mp hi).2]

/-- A finite signed table can be chosen with a prescribed common zero ball b
and an arbitrary cutoff A for the tail. The coefficient C precedes both choices. -/
def Tracks (F : Plane → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b A : ℝ, 0 < b → 0 < A → ∃ J : PL, Signed J ∧
    (∀ P, ‖P‖ ≤ b → J P = 0) ∧
    ∀ P, |F P - J P| ≤ C * (b*‖P‖ + (‖P‖-A)⁺)

variable {F G : Plane → ℝ}

lemma Tracks.add (hf : Tracks F) (hg : Tracks G) : Tracks (fun P => F P + G P) := by
  obtain ⟨C,hC,f⟩ := hf
  obtain ⟨D,hD,g⟩ := hg
  refine ⟨C+D,by positivity,fun b A hb hA => ?_⟩
  obtain ⟨J,hJ,h0,he⟩ := f b A hb hA
  obtain ⟨K,hK,k0,ke⟩ := g b A hb hA
  refine ⟨_,hJ.add hK,fun P hp => by simp [h0 P hp,k0 P hp], fun P => ?_⟩
  rw [PL.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (he P) (ke P))

lemma Tracks.mul (hf : Tracks F) (c : ℝ) : Tracks (fun P => c * F P) := by
  obtain ⟨C,hC,f⟩ := hf
  refine ⟨|c| * C,by positivity,fun b A hb hA => ?_⟩
  obtain ⟨J,hJ,h0,he⟩ := f b A hb hA
  refine ⟨_,hJ.mul c,fun P hp => by simp [h0 P hp],fun P => ?_⟩
  rw [PL.smul_apply,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he P) (abs_nonneg _)

variable {h g : ℝ → ℝ}

lemma Smooth.half (d : Smooth h g) (v : Plane) :
    Tracks (fun P => h (⟪v,P⟫)⁺) := by
  let D := ‖v‖ + 1
  have hv : ‖v‖ ≤ D := by unfold D; linarith
  have hd : 0 < D := by unfold D; positivity
  have bd (P : Plane) : (⟪v,P⟫)⁺ ≤ D*‖P‖ :=
    sup_le ((real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) (by positivity)
  refine ⟨D^2+2*D,by positivity,fun b A hb _ => ?_⟩
  have hδ : 0 < D*b := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (D * A / (D*b))
  have hh := (div_lt_iff₀ hδ).mp hn
  obtain ⟨J,hJ,h0,he⟩ := d.cells v hδ n
  refine ⟨_,hJ,fun P hp => h0 P ((le_posPart _).trans
    ((bd P).trans (mul_le_mul_of_nonneg_left hp hd.le))),fun P => ?_⟩
  let x := (⟪v,P⟫)⁺
  let z := min x (n * (D*b))
  have hx : x ≤ D*‖P‖ := bd P
  have hz : 0 ≤ z := le_min (posPart_nonneg _) (by positivity)
  have hz' : z ≤ x := min_le_left ..
  have hnz : 0 ≤ (‖P‖-A)⁺ := posPart_nonneg _
  have hc : |h z - J P| ≤ D^2*(b*‖P‖) := by
    apply (he P).trans
    calc
      _ ≤ D*b*(D*‖P‖) := mul_le_mul_of_nonneg_left (hz'.trans hx) hδ.le
      _ = _ := by ring
  have ht : |h x - h z| ≤ 2*D*(‖P‖-A)⁺ := by
    apply (d.inc hz').1.trans
    obtain hxm|hxm := le_total x (n * (D*b))
    · rw [show z = x from min_eq_left hxm,sub_self,mul_zero]
      exact mul_nonneg (by positivity) (posPart_nonneg _)
    rw [show z = _ from min_eq_right hxm]
    linarith [mul_le_mul_of_nonneg_left (le_posPart (‖P‖-A)) hd.le]
  change |h x - J P| ≤ _
  apply (abs_sub_le (h x) (h z) (J P)).trans
  apply (add_le_add ht hc).trans
  nlinarith [mul_nonneg (sq_nonneg D) hnz,mul_nonneg hd.le
    (mul_nonneg hb.le (norm_nonneg P))]

lemma Smooth.whole (d : Smooth h g) (v : Plane) :
    Tracks (fun P => h ⟪v,P⟫) := by
  have d' : Smooth (fun x => h (-x)) (fun x => -g (-x)) := by
    refine ⟨by simp [d.start], by simp [d.flat],fun x => ?_, fun x y => ?_,
      fun x => by simpa using d.bound (-x)⟩
    · have hv := (d.deriv (-x)).comp x (hasDerivAt_neg x)
      rw [mul_neg_one] at hv
      exact hv
    · simpa only [neg_sub_neg, abs_sub_comm (g (-y)), abs_sub_comm y] using
        d.lip (-x) (-y)
  have hu := (d.half v).add (d'.half (-v))
  convert hu using 1
  funext P
  rw [inner_neg_left]
  rcases le_total 0 ⟪v,P⟫ with hp|hp
  · rw [posPart_of_nonneg hp,posPart_eq_zero.mpr (neg_nonpos.mpr hp)]
    simp [d.start]
  · rw [posPart_of_nonneg (neg_nonneg.mpr hp),posPart_eq_zero.mpr hp]
    simp [d.start]

/-- Subtract the tangent at zero. A phase shift includes both sine and cosine. -/
lemma centred (a : ℝ) : Smooth (fun x => cos (x+a) - cos a + x*sin a)
    (fun x => -sin (x+a) + sin a) := by
  refine ⟨by simp, by simp, fun x => ?_, fun x y => ?_, fun x => ?_⟩
  · have h := ((hasDerivAt_id' x).add_const a).cos
    simpa using (h.sub_const (cos a)).fun_add ((hasDerivAt_id' x).mul_const (sin a))
  · rw [add_sub_add_right_eq_sub, neg_sub_neg, abs_sub_comm]
    simpa using abs_sin_sub_sin_le (x+a) (y+a)
  · exact abs_le.mpr ⟨by linarith [sin_le_one (x+a), neg_one_le_sin a],
      by linarith [neg_one_le_sin (x+a), sin_le_one a]⟩

lemma sine : Smooth (fun x => sin x - x) (fun x => cos x - 1) := by
  simpa [← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] using centred (-(π/2))

/-- Finite real combinations of phase-shifted cosines on the plane. -/
inductive Wave : (Plane → ℝ) → Prop
| atom (v : Plane) (a : ℝ) : Wave (fun P => cos (⟪v,P⟫ + a))
| add {f g} : Wave f → Wave g → Wave (fun P => f P + g P)
| scale (c : ℝ) {f} : Wave f → Wave (fun P => c * f P)

namespace Wave
variable {f g : Plane → ℝ}

lemma const (c : ℝ) : Wave (fun _ => c) := by simpa using (atom 0 0).scale c

lemma sin (v : Plane) : Wave (fun P => Real.sin ⟪v,P⟫) := by
  simpa [← sub_eq_add_neg, Real.cos_sub_pi_div_two] using atom v (-(π/2))

lemma right (hf : Wave f) (v : Plane) (b : ℝ) :
    Wave (fun P => f P * cos (⟪v,P⟫ + b)) := by
  induction hf with
  | atom u a =>
    convert ((atom (u+v) (a+b)).add (atom (u-v) (a-b))).scale (1/2) using 1
    funext P
    simp only [inner_add_left,inner_sub_left,cos_add,cos_sub,sin_add,sin_sub]
    ring
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | scale c _ ih => simpa only [mul_assoc] using ih.scale c

lemma mul (hf : Wave f) (hg : Wave g) : Wave (fun P => f P * g P) := by
  induction hg with
  | atom v b => exact hf.right v b
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | scale c _ ih => simpa only [mul_left_comm c] using ih.scale c

/-- A centred second difference removes the affine terms. -/
lemma weighted (hf : Wave f) (v : Plane) :
    Tracks (fun P => Real.sin ⟪v,P⟫ ^2 * f P) := by
  induction hf with
  | atom u a =>
    have d := centred a
    have h := ((d.whole u).mul (1/2)).add (((d.whole (u+(v+v))).add
      (d.whole (u-(v+v)))).mul (-1/4))
    convert h using 1
    funext P
    simp only [inner_add_left,inner_sub_left,cos_add,cos_sub,sin_add,sin_sub]
    linear_combination (Real.cos ⟪u,P⟫ * Real.cos a - Real.sin ⟪u,P⟫ * Real.sin a) / 2 *
      Real.sin_sq_add_cos_sq ⟪v,P⟫
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | scale c _ ih => simpa only [mul_left_comm c] using ih.mul c
end Wave

local notation "basis2" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The bounded coordinate map is used on the entire plane. -/
def foldMap (R : ℝ) (P : Plane) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => R * sin (P i / R))

lemma coord_phase (R : ℝ) (P : Plane) (i : Fin 2) :
    ⟪R⁻¹ • basis2 i,P⟫ = P i / R := by
  rw [real_inner_smul_left,real_inner_comm,EuclideanSpace.inner_basisFun_real,div_eq_inv_mul]

lemma foldMap_le {R : ℝ} (hr : 0 < R) (P : Plane) :
    ‖foldMap R P‖ ≤ ‖P‖ ∧ ‖foldMap R P‖ ≤ 2*R := by
  have hh (i : Fin 2) : |foldMap R P i| ≤ |P i| ∧ |foldMap R P i| ≤ R := by
    change |R * sin (P i / R)| ≤ _ ∧ |R * sin (P i / R)| ≤ _
    rw [abs_mul,abs_of_pos hr]
    constructor
    · apply (mul_le_mul_of_nonneg_left abs_sin_le_abs hr.le).trans
      rw [abs_div,abs_of_pos hr,mul_div_cancel₀ _ hr.ne']
    · simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (P i / R)) hr.le
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (hh i).1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    have hsq (i : Fin 2) : foldMap R P i ^ 2 ≤ R^2 :=
      sq_le_sq.mpr ((hh i).2.trans (le_abs_self R))
    nlinarith [hsq 0,hsq 1]

lemma foldMap_error {R : ℝ} (hr : 0 < R) (P : Plane) :
    ‖P - foldMap R P‖ ≤ 2 * ‖P‖^2 / R := by
  have hh (x : ℝ) : |sin x - x| ≤ x^2 := by
    rcases le_total 0 x with hx|hx
    · simpa [pow_two] using (sine.inc hx).2
    · have ht := (sine.inc (neg_nonneg.mpr hx)).2
      rw [abs_sub_comm]
      simpa [pow_two, sub_eq_add_neg,add_comm] using ht
  have he (i : Fin 2) : |(P - foldMap R P) i| ≤ ‖P‖ ^ 2 / R := by
    change |P i - R * sin (P i / R)| ≤ _
    rw [abs_sub_comm]
    calc
      _ = |R * (sin (P i/R) - P i/R)| := by rw [mul_sub,mul_div_cancel₀ _ hr.ne']
      _ ≤ R * (P i / R)^2 := by
        rw [abs_mul,abs_of_pos hr];exact mul_le_mul_of_nonneg_left (hh _) hr.le
      _ = P i ^ 2 / R := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hr.le
        exact sq_le_sq.mpr (by simpa using PiLp.norm_apply_le P i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq (P - foldMap R P),Fin.sum_univ_two,
      mul_div_assoc]
  have hsq (i : Fin 2) : (P - foldMap R P) i ^ 2 ≤ (‖P‖ ^ 2 / R)^2 :=
    sq_le_sq.mpr ((he i).trans (le_abs_self _))
  nlinarith [hsq 0,hsq 1,sq_nonneg (‖P‖ ^ 2 / R)]

/-! ## Binomial averages in the two coordinates -/

/-- One sign takes the two values 1 and -1 with mean s.
Averaging a quadratic error moves its centre by s • v
and adds at most K ‖v‖² to the error. -/
private lemma one_sign {a b s E K : ℝ} {u v : Plane}
    (hs : |s| ≤ 1) (hk : 0 ≤ K)
    (ha : |a| ≤ E + K * ‖u + v‖^2) (hb : |b| ≤ E + K * ‖u - v‖^2) :
    |(1+s)/2*a + (1-s)/2*b| ≤ E + K * ‖v‖^2 + K * ‖u + s • v‖^2 := by
  have hp : 0 ≤ (1+s)/2 := by linarith [(abs_le.mp hs).1]
  have hm : 0 ≤ (1-s)/2 := by linarith [(abs_le.mp hs).2]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hm]
  apply (add_le_add (mul_le_mul_of_nonneg_left ha hp) (mul_le_mul_of_nonneg_left hb hm)).trans
  rw [norm_add_sq_real,norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [show 0 ≤ K * s^2 * ‖v‖^2 by positivity]

private lemma signs {s q : Plane → ℝ} (hs : Wave s) (h : ∀ P, |s P| ≤ 1) (v : Plane)
    {E K : ℝ} (hk : 0 ≤ K) {z : Plane → Plane} {F : Plane → Plane → ℝ}
    (hF : ∀ x, Wave (F x)) (bd : ∀ x P, |F x P - q P| ≤ E + K * ‖x + z P‖^2)
    (n : ℕ) : ∃ G : Plane → Plane → ℝ, (∀ x, Wave (G x)) ∧
      ∀ x P, |G x P - q P| ≤ E + n*K*‖v‖^2 + K*‖x + (z P + (n*s P) • v)‖^2 := by
  induction n with
  | zero => exact ⟨F,hF,fun x P => by simpa using bd x P⟩
  | succ n ih =>
    obtain ⟨G,hG,b⟩ := ih
    refine ⟨fun x P => (1+s P)/2 * G (x+v) P + (1-s P)/2 * G (x-v) P,fun x => ?_,fun x P => ?_⟩
    · simp only [div_eq_inv_mul,show ∀ y : ℝ, 1-y=1+(-1)*y from fun _ => by ring]
      exact ((((Wave.const 1).add hs).scale _).mul (hG _)).add
        ((((Wave.const 1).add (hs.scale (-1))).scale _).mul (hG _))
    let u := x + (z P + (n*s P) • v)
    have a := b (x+v) P
    have d := b (x-v) P
    rw [show x+v+(z P+(n*s P) • v)=u+v by unfold u; abel] at a
    rw [show x-v+(z P+(n*s P) • v)=u-v by unfold u; abel] at d
    rw [Nat.cast_succ,add_mul _ _ (s P),one_mul,add_smul,← add_assoc (z P),← add_assoc x]
    convert one_sign (h P) hk a d using 1
    · congr 1; ring
    · unfold u; ring

/-- Dividing by max a ‖x‖ preserves a Lipschitz estimate. -/
private lemma divide {a L C : ℝ} (ha : 0 < a) (hc : 0 ≤ C)
    {f : Plane → ℝ} (size : ∀ x, |f x| ≤ C * max a ‖x‖)
    (lip : ∀ x y, |f x-f y| ≤ L*‖x-y‖) (x y : Plane) :
    |f x/max a ‖x‖ - f y/max a ‖y‖| ≤ ((L+C)/a)*‖x-y‖ := by
  let d (x : Plane) := max a ‖x‖
  have pos (x) : 0 < d x := lt_max_of_lt_left ha
  have bound : |f y / d y| ≤ C := by
    rw [abs_div,abs_of_pos (pos _),div_le_iff₀ (pos _)]
    exact size y
  have ds : |d y-d x| ≤ ‖x-y‖ := by
    rw [abs_sub_comm]
    exact (abs_max_sub_max_le_max ..).trans (max_le (by simp) (abs_norm_sub_norm_le ..))
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (le_max_left a ‖x‖) (abs_nonneg _)).trans ?_
  change |f x/d x - f y/d y| * d x ≤ _
  rw [← abs_of_pos (pos x), ← abs_mul,abs_of_pos (pos x),
    show (f x/d x - f y/d y)*d x = f x-f y + (f y/d y)*(d y-d x) by
      field_simp [(pos x).ne',(pos y).ne'];ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,add_mul]
  exact add_le_add (lip x y) (mul_le_mul bound ds (abs_nonneg _) hc)

/-- Average the function over n signs in each coordinate, centred at
the two sine coordinates. The signs contribute a total variance ≤ 2R²/n. -/
private lemma bernstein {R ε L : ℝ} (hr : 0 < R) (he : 0 < ε)
    {g : Plane → ℝ} (lip : ∀ x y, |g x-g y| ≤ L*‖x-y‖) :
    ∃ G, Wave G ∧ ∀ P, |G P - g (foldMap R P)| ≤ ε := by
  let K := L^2/(2*ε)
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (4*K*R^2/ε)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let v (i) := (R/n) • basis2 i
  let s (i : Fin 2) (P : Plane) := sin (P i / R)
  have hs (i) : Wave (s i) := by
    unfold s
    simp_rw [←coord_phase]
    exact Wave.sin _
  let q (P) := g (foldMap R P)
  have start (x P : Plane) : |g x-q P| ≤ ε/2 + K*‖x + -foldMap R P‖^2 := by
    apply (lip ..).trans
    rw [←sub_eq_add_neg]
    unfold K
    field_simp
    nlinarith only [sq_nonneg (L*‖x-foldMap R P‖-ε)]
  obtain ⟨G,hG,b⟩ := signs (hs 0) (fun _ => abs_sin_le_one _) (v 0) hk
    (z:=fun P => -foldMap R P) (F:=fun x _ => g x) (fun _ => Wave.const _) start n
  obtain ⟨H,hH,c⟩ := signs (hs 1) (fun _ => abs_sin_le_one _) (v 1) hk hG b n
  refine ⟨_,hH 0,fun P => (c 0 P).trans ?_⟩
  have step (i) : (n*s i P) • v i = foldMap R P i • basis2 i := by
    unfold v
    rw [smul_smul]
    congr 1
    change n*s i P*(R/n) = R*s i P
    field_simp
  have sum := (basis2).sum_repr (foldMap R P)
  simp only [Fin.sum_univ_two,EuclideanSpace.basisFun_repr] at sum
  have hv (i) : ‖v i‖ = R/n := by
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hp),(basis2).norm_eq_one,mul_one]
  rw [zero_add,step,step,add_assoc (-foldMap R P),sum,neg_add_cancel,norm_zero,hv,hv]
  field_simp
  linarith only [(div_lt_iff₀ he).mp hn]

lemma wave_tracks (R : ℝ) {g : Plane → ℝ} (hg : Wave g) :
    Tracks (fun P => ‖foldMap R P‖^2 * g P) := by
  have h (i : Fin 2) := (hg.weighted (R⁻¹ • basis2 i)).mul (R^2)
  convert (h 0).add (h 1) using 1
  funext P
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,coord_phase]
  change ((R * sin (P 0/R))^2 + (R * sin (P 1/R))^2) * g P = _
  ring

/-- One quadratic estimate on the whole plane and an independent linear
estimate at infinity. The linear constant is chosen before the accuracy. -/
lemma two_scales (f : PL) (hz : ∀ᶠ P in 𝓝 0, f P = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∃ Q : Plane → ℝ, Tracks Q ∧
      ∀ P, |f P - Q P| ≤ η*‖P‖^2 ∧ |f P - Q P| ≤ D*‖P‖ := by
  obtain ⟨L,hL⟩ := f.isPL.exists_lipschitz
  let D := 2*(L:ℝ)+2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,fun η he => ?_⟩
  let R := D/η
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp hz
  have hz' : ∀ x : Plane, ‖x‖ < a → f x = 0 :=
    fun x hx => hball (by simpa [Metric.mem_ball] using hx)
  let d (x : Plane) := max a ‖x‖
  have pos (x : Plane) : 0 < d x := lt_max_of_lt_left ha
  have lip (x y : Plane) : |f x-f y| ≤ L*‖x-y‖ := by
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs] using hL.dist_le_mul x y
  have bound (x : Plane) : |f x| ≤ (L:ℝ) * d x := by
    have e : |f x| ≤ L*‖x‖ := by simpa [hz' 0 (by simpa)] using lip x 0
    exact e.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  have normed (x : Plane) : |f x/d x| ≤ ((L:ℝ)/a)*d x := by
    rw [abs_div,abs_of_pos (pos _)]
    refine ((div_le_iff₀ (pos x)).mpr (bound x)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
  let g (x : Plane) := f x/d x/d x
  have exact_g (x : Plane) : ‖x‖^2*g x = f x := by
    unfold g
    rcases lt_or_ge ‖x‖ a with h|h
    · simp [hz' x h]
    · unfold d; rw [max_eq_right h];field_simp [(ha.trans_le h).ne']
  obtain ⟨w,hw,prec⟩ := bernstein hr (inv_pos.mpr hr)
    (divide ha (by positivity) normed (divide ha (by positivity) bound lip))
  refine ⟨_,wave_tracks R hw,fun P => ?_⟩
  let x := foldMap R P
  obtain ⟨hxp,hxr⟩ := foldMap_le hr P
  have hi : |f x - ‖x‖^2*w P| ≤ ‖x‖^2 * R⁻¹ := by
    rw [←exact_g x,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (prec P) (sq_nonneg _)
  have hf : |f P-f x| ≤ (L:ℝ) * ‖P-x‖ := by
    simpa [Real.dist_eq,dist_eq_norm] using hL.dist_le_mul P x
  change |f P - ‖x‖^2*w P| ≤ _ ∧ |f P - ‖x‖^2*w P| ≤ _
  have hk := (abs_sub_le (f P) (f x) (‖x‖^2*w P)).trans (add_le_add hf hi)
  change ‖x‖ ≤ ‖P‖ at hxp
  change ‖x‖ ≤ 2*R at hxr
  constructor
  · apply hk.trans
    calc
      _ ≤ L * (2*‖P‖^2/R) + ‖P‖^2 * R⁻¹ := by
        gcongr
        exact foldMap_error hr _
      _ ≤ D * ‖P‖^2 / R := by
        rw [← div_eq_mul_inv, ← mul_div_assoc, ← add_div]
        apply div_le_div_of_nonneg_right _ hr.le
        unfold D; nlinarith [sq_nonneg ‖P‖]
      _ = _ := by unfold R; field_simp
  · apply hk.trans
    have hu : ‖P-x‖ ≤ 2*‖P‖ := (norm_sub_le ..).trans (by linarith)
    have hv : ‖x‖^2 ≤ ‖P‖*(2*R) := by rw [sq];gcongr
    calc
      _ ≤ L * (2*‖P‖) + ‖P‖*(2*R) * R⁻¹ := by gcongr
      _ = _ := by unfold D; field_simp


variable {t a : ℝ}

/-- This shell covers the quadratic error on the annulus [a/2,a].
The outermost shell also covers a linear tail. -/
private def shell (a : ℝ) := (2*a) • buffer (a/8)

private def fee (t a : ℝ) := 8*a*potential t (a/8)

private lemma paid (t : ℝ) (ha : 0 < a) : Pays t (shell a) (fee t a) := by
  unfold fee
  rw [show 8*a*potential t (a/8) = 2*a*(4*potential t (a/8)) by ring]
  exact (pays_buffer t (show 0 < a/8 by positivity)).smul (by positivity)

private lemma covers (ha : 0 < a) {P : Plane} (hp : a/2 ≤ ‖P‖) :
    a*‖P‖ ≤ shell a P := by
  have hu := buffer_bound (a:=a/8) (P:=P) (by linarith)
  rw [shell,PL.smul_apply]
  linarith [mul_le_mul_of_nonneg_left hu ha.le]

private def total (t a : ℝ) := 16*a*log (1+16*t/a)

/-- Squaring 1+x ≤ exp x gives a telescoping bound for a single
hinge. The costs of all consecutive dyadic shells then add up to ≤ 256t. -/
private lemma step (ht : 0 < t) (ha : 0 < a) :
    fee t a + total t (a/2) ≤ total t a := by
  let x := a/(16*t)
  have hx : 0 < x := by unfold x; positivity
  have e : exp (-(x+x)) ≤ ((1+x)^2)⁻¹ := by
    rw [exp_neg,exp_add,← sq]
    gcongr
    simpa [add_comm] using add_one_le_exp x
  have id : (1+16*t/(a/2))/(1+16*t/a)^2 = 1-((1+x)^2)⁻¹ := by
    unfold x; field_simp; ring
  have b := log_le_log (show 0 < (1+16*t/(a/2))/(1+16*t/a)^2 by positivity)
    (show (1+16*t/(a/2))/(1+16*t/a)^2 ≤ 1-exp (-(x+x)) by rw [id];gcongr)
  rw [log_div (by positivity) (by positivity),log_pow,
      show x+x = a/8/t by unfold x;ring] at b
  unfold fee total potential
  push_cast at b
  linarith [mul_le_mul_of_nonneg_left b ha.le]

private lemma sum_bound (ht : 0 < t) (ha : 0 < a) :
    0 ≤ total t a ∧ total t a ≤ 256*t := by
  have h : 0 < 16*t/a := by positivity
  refine ⟨mul_nonneg (by positivity) (log_nonneg (by linarith)),?_⟩
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < 1+16*t/a by positivity))
    (by positivity : 0 ≤ 16*a)).trans
  field_simp
  linarith

private lemma inner {ε C : ℝ} {f : PL} (hz : ∀ᶠ P in 𝓝 0, f P = 0)
    (ht : 0 < t) (he : 0 < ε) (hc : 0 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ (∀ P, ‖P‖ ≤ b → f P = 0) ∧ C * fee t b ≤ ε := by
  obtain ⟨a,ha,hu⟩ := Metric.mem_nhds_iff.mp hz
  by_contra! bad
  have many (n : ℕ) : ∀ b, 0 < b → b < a → n*ε ≤ C*total t b := by
    induction n with
    | zero => exact fun b hb _ => by simpa using mul_nonneg hc (sum_bound ht hb).1
    | succ n ih =>
      intro b hb u
      have h := bad b hb (fun P hp => hu (by simpa [Metric.mem_ball] using hp.trans_lt u))
      rw [Nat.cast_succ]
      linarith only [h,ih (b/2) (by positivity) (by linarith),
        mul_le_mul_of_nonneg_left (step ht hb) hc]
  obtain ⟨n,h⟩ := exists_nat_gt (C*total t (a/2)/ε)
  exact ((div_lt_iff₀ he).mp h).not_ge (many n _ (by positivity) (by linarith))

private lemma guards (ht : 0 < t) (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    ∃ (W : PL) (cost : ℝ), Pays t W cost ∧ cost ≤ 256*t ∧
      ∀ P, b < ‖P‖ → min a ‖P‖ * ‖P‖ ≤ W P := by
  have aux (n : ℕ) (a : ℝ) (ha : 0 < a) :
      ∃ (W : PL) (cost : ℝ), Pays t W cost ∧ cost ≤ total t a ∧
        ∀ P, a*(1/2:ℝ)^n < ‖P‖ → min a ‖P‖ * ‖P‖ ≤ W P := by
    induction n generalizing a with
    | zero =>
      refine ⟨_,_,paid t ha,?_,fun P h => ?_⟩
      · linarith [step ht ha,(sum_bound ht (half_pos ha)).1]
      · simp only [pow_zero,mul_one] at h
        rw [min_eq_left h.le]
        exact covers ha (by linarith)
    | succ n ih =>
      obtain ⟨W,c,hW,low,hit⟩ := ih (a/2) (by positivity)
      refine ⟨_,_,(paid t ha).add hW, (add_le_add_right low _).trans (step ht ha),fun P h => ?_⟩
      rw [PL.add_apply]
      rcases le_or_gt (a/2) ‖P‖ with big|small
      · apply (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg P)).trans
        exact (covers ha big).trans (le_add_of_nonneg_right (hW.isSum.nonneg P))
      have u : a/2*(1/2:ℝ)^n < ‖P‖ := by rw [pow_succ] at h; linarith
      have h' := hit P u
      rw [min_eq_right small.le] at h'
      rw [min_eq_right (by linarith : ‖P‖ ≤ a)]
      exact h'.trans (le_add_of_nonneg_left ((paid t ha).isSum.nonneg _))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hb ha) (by norm_num : (1/2:ℝ)<1)
  obtain ⟨W,c,g,low,hit⟩ := aux n a ha
  exact ⟨W,c,g,low.trans (sum_bound ht ha).2,fun P h =>
    hit P (lt_trans (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hn) h)⟩

end FinitePlane
open FinitePlane

/-- Upper offers use only the algebraic price of two lists.
A lower offer for f is the negative of an upper offer for −f. -/
@[expose] public def offers (t : ℝ) (f : PL) : Set ℝ :=
  {q | ∃ l m : List Pair, (∀ p ∈ l, p.b < 0) ∧ (∀ p ∈ m, p.b < 0) ∧
    f + hinges l ≤ hinges m ∧ q = quoteList t m - quoteList t l}

@[expose] public def quote (t : ℝ) (f : PL) : ℝ := sInf (offers t f)

/-- The two ends are paid for by the *same* positive error table. -/
@[expose] public def FiniteHingeBounds (t : ℝ) (f : PL) : Prop :=
   ∀ ε > 0, ∃ u ∈ offers t f, ∃ l ∈ offers t (-f), u + l ≤ ε

private lemma offers_of_tables {t q : ℝ} {p n e f : PL}
    (hp : IsSum p) (hn : IsSum n) (he : Pays t e q)
    (bd : ∀ x, |f x - (p x - n x)| ≤ e x) :
    ∃ u ∈ offers t f, ∃ l ∈ offers t (-f), u + l ≤ 2 * q := by
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨l, hl, rfl⟩ := hn.exists_list
  obtain ⟨m, hm, rfl, rfl⟩ := he.toList
  refine ⟨_, ⟨l,s ++ m,hl,fun d h => (List.mem_append.mp h).elim (hs d) (hm d),?_,rfl⟩,
    _,⟨s,l ++ m,hs,fun d h => (List.mem_append.mp h).elim (hl d) (hm d),?_,rfl⟩,?_⟩
  · intro x
    simp only [hinges_append, PL.add_apply]
    linarith only [(abs_le.mp (bd x)).2]
  · intro x
    simp only [hinges_append, PL.add_apply,PL.neg_apply]
    linarith only [(abs_le.mp (bd x)).1]
  · simp only [quoteList_append]
    linarith

/-- Every profile used below vanishes on a neighbourhood of the origin. -/
@[expose] public def Flat (f : PL) : Prop := ∀ᶠ P in 𝓝 0, f P = 0

public lemma Flat.checks {I : Type} [Finite I] {f : PL} (g : I → PL)
    (neg : ∀ i, g i 0 < 0) (h : ∀ P, (∀ i, g i P ≤ 0) → f P = 0) : Flat f := by
  have hs : ∀ᶠ P in 𝓝 0, ∀ i, g i P ≤ 0 :=
    eventually_all.mpr fun i =>
      ((g i).continuous.continuousAt.eventually (gt_mem_nhds (neg i))).mono fun _ e => e.le
  exact hs.mono h

/-- The same two tables bound every profile that vanishes near zero. -/
public theorem finite_hinge_bounds {t : ℝ} {f : PL} (hz : Flat f) (ht : 0 < t) :
    FiniteHingeBounds t f := by
  intro ε he
  let η := ε / (1024*t)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨D,hd,hD⟩ := two_scales f hz
  obtain ⟨Q,⟨C,hc,hC⟩,hq⟩ := hD η hη
  let A := (D+C)/η
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨b,hb,h0,hb'⟩ := inner hz ht (by positivity : 0 < ε/4) hc
  obtain ⟨J,⟨p,n,hp,hn,rfl⟩,hj,heJ⟩ := hC b A hb ha
  obtain ⟨W,w,hw,hiW,hpW⟩ := guards ht ha hb
  have err := (hw.smul hη.le).add ((paid t hb).smul hc)
  suffices bd : ∀ x, |f x - (p x - n x)| ≤ (η • W + C • shell b) x by
    obtain ⟨u,h₁,l,h₂,h₃⟩ := offers_of_tables hp hn err bd
    have cost := mul_le_mul_of_nonneg_left hiW hη.le
    rw [show η*(256*t) = ε/4 by unfold η; field_simp; ring] at cost
    exact ⟨u,h₁,l,h₂,h₃.trans (by linarith)⟩
  intro P
  rcases le_or_gt ‖P‖ b with hs|hs
  · rw [h0 P hs,←PL.sub_apply,hj P hs, sub_self,abs_zero]
    exact err.isSum.nonneg P
  have large : |f P-Q P| + C*(‖P‖-A)⁺ ≤ η*W P := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hpW P hs) hη.le)
    rcases le_total ‖P‖ A with h|h
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero,add_zero,min_eq_right h,← sq]
      exact (hq P).1
    rw [posPart_of_nonneg (sub_nonneg.mpr h),min_eq_left h,← mul_assoc,
      show η*A = D+C by unfold A;field_simp]
    linarith only [(hq P).2,mul_nonneg hc ha.le]
  have small := mul_le_mul_of_nonneg_left (covers hb (by linarith : b/2 ≤ ‖P‖)) hc
  rw [PL.add_apply,PL.smul_apply,PL.smul_apply,←PL.sub_apply]
  apply (abs_sub_le (f P) (Q P) ((p-n) P)).trans
  linarith only [heJ P,large,small]

end OAI.NumberTheory.ExtendedRiemannHypothesis
