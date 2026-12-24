module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Integration.Annulus
public import RH.Geometry.Integration.Reverse

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace ArcCost

variable {ρ f : Plane → ℝ} {a b m q : ℝ} {k : ℕ}

variable {g : Plane → ℝ} {K M t h : ℝ}

/-- The two prices use the same angular samples.  The second shell has radii
multiplied by t. The angles may be unchanged or reversed. -/
structure Pairing (f g : Plane → ℝ) (K M t : ℝ) : Prop where
  tp : 0 < t
  kp : 0 ≤ K
  mp : 0 ≤ M
  off : ∀ P, ‖P‖ ≤ 1 → f P = 0
  nn : ∀ P, 0 ≤ f P
  cap : ∀ P, f P ≤ M
  atR : ∀ r : ℝ, ∃ u, ArcCost.circle (fun x => f (point r x)) u
  shift : ∀ r r' x, |f (point r x) - f (point r' x)| ≤ K*|r-r'|
  match_angles : ∃ φ : ℝ → ℝ,
    (∀ {u m}, circle u m → circle (fun x => u (φ x)) m) ∧
    ∀ r x, g (point r x) = t*f (point (r/t) (φ x))

theorem Pairing.of_pl (p : PL) (ht : 0 < t) (hm : 0 ≤ M)
    (off : ∀ P, ‖P‖ ≤ 1 → p P = 0)
    (nn : ∀ P, 0 ≤ p P) (cap : ∀ P, p P ≤ M)
    (φ : ℝ → ℝ) (same : ∀ {u m}, circle u m → circle (fun x => u (φ x)) m)
    (eq : ∀ r x, g (point r x) = t*p (point (r/t) (φ x))) :
    ∃ K, Pairing p g K M t := by
  obtain ⟨K,hK⟩ := p.exists_lipschitz
  refine ⟨K,ht,K.coe_nonneg,hm,off,nn,cap,?_,?_,φ,same,eq⟩
  · intro r
    obtain ⟨u,hc⟩ := (Pieces.pl (p.preScale r)).admits
    refine ⟨u,?_⟩
    simpa only [Has,PL.preScale_apply,point_mul r] using hc
  · intro r s x
    have u := hK.dist_le_mul (point r x) (point s x)
    rw [Real.dist_eq,dist_eq_norm,point_mul r,point_mul s,← sub_smul,norm_smul,
      point_one,mul_one,Real.norm_eq_abs] at u
    rw [point_mul r,point_mul s]
    exact u

def mesh (h : ℝ) (n : ℕ) := 1 + n*h

lemma mesh_pos (hp : 0 < h) (n) : 0 < mesh h n := by unfold mesh; positivity

lemma mesh_next (h : ℝ) (n) : mesh h (n+1) = mesh h n + h := by
  unfold mesh; push_cast; ring

lemma Pairing.grid (s : Pairing f g K M t) (hp : 0 < h) (N : ℕ) :
    ∃ C D, Budget (inside f (mesh h N)) C ∧
      Budget (inside (fun P => -g P) (t * mesh h N)) D ∧
      C+D ≤ 2*π*(K*h)*(1-1/mesh h N) := by
  obtain ⟨φ,same,reflect⟩ := s.match_angles
  have tp := s.tp
  induction N with
  | zero =>
    refine ⟨0,0, Budget.disk ?_,Budget.disk ?_,by simp [mesh]⟩
    · intro r hr le x _
      have l : r ≤ 1 := by simpa [mesh] using le
      exact (s.off _ (by simpa [point_norm,abs_of_pos hr] using l : ‖point r x‖ ≤ 1)).le
    · intro r _ _ x _
      rw [reflect,neg_nonpos]
      exact mul_nonneg tp.le (s.nn _)
  | succ n ih =>
    obtain ⟨C,D,c,d,paid⟩ := ih
    let a := mesh h n
    let b := mesh h (n+1)
    have a0 := mesh_pos hp n
    have b0 := mesh_pos hp (n+1)
    have inc : b = a + h := mesh_next h n
    have ab : a < b := by rw [inc]; linarith
    obtain ⟨w,u⟩ := s.atR a
    have left := u.add (circle.const (K*h))
    have right := ((circle.const (K*h)).sub (same u)).scale t
    have bound (r x) (ar : a < r) (rb : r ≤ b) :
        |f (point r x) - f (point a x)| ≤ K*h := by
      refine (s.shift _ _ _).trans (mul_le_mul_of_nonneg_left ?_ s.kp)
      rw [abs_of_pos (sub_pos.mpr ar)]
      linarith
    have part : ∀ r, a < r → r ≤ b → ∀ x ∈ Ioo (0:ℝ) (2*π),
        f (point r x) ≤ f (point a x)+K*h := by
      intro r ar rb x _
      linarith only [(abs_le.mp (bound r x ar rb)).2]
    have reverse : ∀ r, t*a < r → r ≤ t*b → ∀ x ∈ Ioo (0:ℝ) (2*π),
        -g (point r x) ≤ t*(K*h - f (point a (φ x))) := by
      intro r ar rb x _
      rw [reflect,←mul_neg]
      apply mul_le_mul_of_nonneg_left _ tp.le
      have l := (lt_div_iff₀ tp).mpr ((mul_comm a t).trans_lt ar)
      have r' := (div_le_iff₀ tp).mpr (rb.trans_eq (mul_comm t b))
      linarith only [(abs_le.mp (bound _ (φ x) l r')).1]
    refine ⟨_,_,c.layer a0 ab left part,
      d.layer (mul_pos tp a0) (mul_lt_mul_of_pos_left ab tp) right reverse,?_⟩
    have same : t * (π*(K*h)-w) * (1/(t*a)-1/(t*b)) = (π*(K*h)-w)*(1/a-1/b) := by
      have ha : 0 < a := a0
      have hb : 0 < b := b0
      field_simp
    change C + (w+π*(K*h))*(1/a-1/b) + (D+t*(π*(K*h)-w)*(1/(t*a)-1/(t*b))) ≤
      2*π*(K*h)*(1-1/b)
    change C+D ≤ 2*π*(K*h)*(1-1/a) at paid
    rw [same]
    linarith only [paid]

/-- Choose the mesh width and the truncation before sampling any angle. -/
theorem Pairing.balance (s : Pairing f g K M t) {ε : ℝ} (ep : 0 < ε) :
    ∃ C D, Budget f C ∧ Budget (fun P => -g P) D ∧ C+D ≤ ε := by
  obtain ⟨_,_,reflect⟩ := s.match_angles
  have kp := s.kp
  have mp := s.mp
  let h := ε/(4*π*K+1)
  have hp : 0 < h := by unfold h; positivity
  have cost : 2*π*(K*h) ≤ ε/2 := by
    have eq : h*(4*π*K+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,hp]
  let N := ⌊(2*π*M/ε)/h⌋₊+1
  have hN : (2*π*M/ε)/h < (N:ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2*π*M/ε)/h)
  have pos := mesh_pos hp N
  have tail : π*M*(1/mesh h N) ≤ ε/2 := by
    have hN' : 2*π*M/ε < mesh h N :=
      ((div_lt_iff₀ hp).mp hN).trans (lt_add_of_pos_left _ zero_lt_one)
    rw [← mul_div_assoc,mul_one,div_le_iff₀ pos]
    linarith only [(div_lt_iff₀ ep).mp hN']
  obtain ⟨C,D,c,d,fee⟩ := s.grid hp N
  refine ⟨_,_,c.beyond pos s.cap,d.extend ?_,?_⟩
  · intro r _ _ x _
    rw [reflect,neg_nonpos]
    exact mul_nonneg s.tp.le (s.nn _)
  · have c' := fee.trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity : 0 ≤ 1/mesh h N)))
    linarith only [c',tail,cost]

lemma Budget.allow {v : ℝ} (h : Budget f v) : Allowance f v :=
  fun _ hw => ⟨v,h,hw.le⟩
end ArcCost
