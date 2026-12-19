module
public import RH.Geometry.Integration.Annulus

@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace ArcCost

variable {ρ f : Plane → ℝ} {a b m q : ℝ} {k : ℕ}

def rays (ρ f : Plane → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ ρ (point 1 x) then f (point 1 x) else 0

lemma Annulus.start (u : Annulus ρ f m) (ha : 0 < a) (x : ℝ) :
    ¬ a/(a/2) ≤ ρ (point 1 x) := by
  intro h
  have e := (div_le_iff₀ (by positivity : 0 < a/2)).mp (h.trans (u.top _ (point_one x)))
  linarith

theorem Annulus.rays (u : Annulus ρ f m) (ha : 0 < a) (q : ℝ) :
    ∃ V : ℕ → ℝ, (∀ n, ArcCost.circle (ArcCost.rays ρ f (a/(a/2*q^n))) (V n)) ∧ V 0 = 0 ∧
      (∀ n, V n ≤ m) := by
  have cut (n : ℕ) : ∃ v, ArcCost.circle (ArcCost.rays ρ f (a/(a/2*q^n))) v :=
    (u.level.gate u.bill (a/(a/2*q^n))).admits
  choose V hV using cut
  have bound (n) : V n ≤ m := (hV n).compare u.circle fun x _ => by
    unfold ArcCost.rays; split; exact le_rfl;exact u.nn _
  refine ⟨V,hV,?_,bound⟩
  · have z (x) : ArcCost.rays ρ f (a/(a/2*q^0)) x = 0 := by simp [ArcCost.rays,u.start ha x]
    exact le_antisymm ((hV _).compare ArcCost.circle.zero fun x _ => (z x).le)
      (ArcCost.circle.zero.compare (hV _) fun x _ => (z x).ge)

theorem Annulus.upper_grid (u : Annulus ρ f m) (ha : 0 < a) (hq : 1 < q) (hb : b ≤ a*q^k)
    (N : ℕ) : ∃ y, Budget (inside (bandCost ρ f a b) (a/2*q^N)) y ∧ y ≤ (q-1)*((k:ℝ)+1)*m := by
  have q0 : 0 < q := by linarith
  let R (n : ℕ) := a/2*q^n
  have rp (n) : 0 < R n := by unfold R; positivity
  have rm (n) : R (n+1) = R n * q := by unfold R;rw [pow_succ,mul_assoc]
  have ri (n) : R n < R (n+1) := by rw [rm];exact lt_mul_of_one_lt_right (rp _) hq
  have rr : R 0 = a/2 := by simp [R]
  obtain ⟨V,hv,z,bound⟩ := u.rays ha q
  refine ⟨(q-1)*window V k N,?_,?_⟩
  · induction N with
    | zero =>
      rw [show a/2*q^0 = a/2 by simp,show window V k 0 = 0 by simp [window,z],mul_zero]
      apply Budget.disk
      intro r hr ar x _
      have e := mul_le_mul_of_nonneg_left (u.top _ (point_one x)) hr.le
      rw [u.on_ray hr,ite_eq_right (fun c => (show r*ρ (point 1 x) < a by linarith).not_ge c.1)]
    | succ n ih =>
      have l := ((hv (n+1)).sub (hv (n-k))).scale (R (n+1))
      rw [window_step,mul_add]
      have eq : (q-1)*(V (n+1) - V (n-k)) =
          R (n+1) * (V (n+1) - V (n-k)) * (1/R n-1/R (n+1)) := by
        have := rp n
        rw [rm];field_simp
      rw [eq]
      apply ih.layer (rp n) (ri n) l
      intro r hr rt x _
      change R n < r at hr
      have r0 := (rp n).trans hr
      have right (c : a ≤ r*ρ (point 1 x)) : a / R (n+1) ≤ ρ (point 1 x) := by
        have j := pos_of_mul_pos_right (ha.trans_le c) r0.le
        rw [div_le_iff₀ (rp _), mul_comm]
        exact c.trans (mul_le_mul_of_nonneg_right rt j.le)
      have left (c : a/R (n-k) ≤ ρ (point 1 x)) : b < r*ρ (point 1 x) := by
        rcases le_or_gt k n with e|e
        · have j : 0 < ρ (point 1 x) := (div_pos ha (rp _)).trans_le c
          rw [div_le_iff₀ (rp _)] at c
          have i : R n = R (n-k) * q^k := by
            unfold R;rw [mul_assoc,← pow_add,Nat.sub_add_cancel e]
          refine lt_of_le_of_lt (hb.trans ?_) (mul_lt_mul_of_pos_right hr j)
          rw [i,mul_right_comm,mul_comm (R (n-k))]
          exact mul_le_mul_of_nonneg_right c (by positivity)
        · rw [Nat.sub_eq_zero_of_le e.le,rr] at c
          exact False.elim (u.start ha x c)
      rw [u.on_ray r0]
      split
      next e =>
        rw [ArcCost.rays,ArcCost.rays,ite_eq_left (right e.1),ite_eq_right (fun c => e.2.not_gt (left c)),sub_zero]
        exact mul_le_mul_of_nonneg_right rt (u.nn _)
      next =>
        apply mul_nonneg (rp _).le
        apply sub_nonneg.mpr
        unfold ArcCost.rays
        split
        next c =>
          rw [ite_eq_left ((div_le_div_of_nonneg_left ha.le (rp _) (by
            apply (strictMono_nat_of_lt_succ ri).monotone;omega)).trans c)]
        next => split <;> first | exact u.nn _ | exact le_rfl
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hq.le)
    exact (Finset.sum_le_sum (s:=Finset.range (k+1)) (fun j _ => bound (N-j))).trans_eq (by simp)

/-- A uniform bound on the strip controls the tail at large radius.
No positive lower bound on ρ is needed. -/
theorem Annulus.upper {M : ℝ} (u : Annulus ρ f m) (ha : 0 < a) (hb : a ≤ b)
    (cap : ∀ P, ρ P ≤ b → f P ≤ M) :
    Allowance (bandCost ρ f a b) ((log b - log a) * m) := by
  rw [← log_div (ha.trans_le hb).ne' ha.ne']
  intro w hw
  let L := log (b/a)
  have mp := u.mpos
  let d := (w-L*m)/(2*m+1)
  have dp : 0 < d := div_pos (sub_pos.mpr hw) (by positivity)
  let k := ⌊(L+d)*(L+1)/d⌋₊ + 1
  have hk : (L+d)*(L+1)/d < (k:ℝ) := by
    simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((L+d)*(L+1)/d)
  let q := 1+(L+d)/k
  obtain ⟨hq,hb',hkp⟩ := ratio ha hb dp hk
  let R := a/2
  have rp : 0 < R := by unfold R; positivity
  let N := ⌊(π*max M 0/(d*R))/(q-1)⌋₊ + 1
  have hN : (π*max M 0/(d*R))/(q-1) < (N:ℝ) := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((π*max M 0/(d*R))/(q-1))
  obtain ⟨y,hg,hy⟩ := u.upper_grid ha hq hb' N
  have hM (P) : bandCost ρ f a b P ≤ max M 0 := by
    unfold bandCost indicator
    split
    next i => exact (cap P i.2).trans (le_max_left ..)
    next => exact le_max_right ..
  refine ⟨_,hg.beyond (mul_pos rp (pow_pos (zero_lt_one.trans hq) _)) hM,?_⟩
  have cost : d*(2*m+1) = w-L*m := div_mul_cancel₀ _ (by positivity)
  exact (add_le_add (hy.trans (mul_le_mul_of_nonneg_right hkp mp))
    (tail_bound rp dp hq hN)).trans_eq (by unfold L at cost; linarith only [cost])

/-- On the inner interval charge the nonnegative difference. On the two
outer intervals charge the full profile. Shared endpoints have zero cost. -/
theorem Annulus.trim {g : Plane → ℝ} {n c d s t M : ℝ}
    (u : Annulus ρ f m) (v : Annulus ρ g n)
    (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (cap : ∀ P, ρ P ≤ d → f P ≤ M) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (order : ∀ X, t * g X ≤ s * f X) :
    Allowance (fun X => s * bandCost ρ f a d X - t * bandCost ρ g b c X)
      (s * ((log d - log a) * m) - t * ((log c - log b) * n)) := by
  have h : Annulus ρ (fun X => s * f X - t * g X) (s*m - t*n) := by
    refine ⟨u.level,?_, (u.circle.scale s).sub (v.circle.scale t),
      fun X => sub_nonneg.mpr (order X), u.stretch, ?_, u.top⟩
    · apply u.bill.branch v.bill (fun x y => s*x - t*y)
      intro p q
      convert Pieces.pair (s • p - t • q) using 1
      ext
      simp
    · intro r hr X
      rw [u.linear r hr, v.linear r hr]
      ring
  have hb := ha.trans_le ab
  have left := u.upper ha ab (fun X e => cap X (e.trans (bc.trans cd)))
  have right := u.upper (hb.trans_le bc) cd cap
  have both := (h.upper hb bc (M:=s*M) (fun X e =>
    (sub_le_self _ (mul_nonneg ht (v.nn X))).trans
      (mul_le_mul_of_nonneg_left (cap X (e.trans cd)) hs))).add ((left.add right).scale hs)
  convert both.weaken (g:=fun X => s * bandCost ρ f a d X - t * bandCost ρ g b c X) ?_ using 1
  · ring
  intro X
  have pos (i j) : 0 ≤ bandCost ρ f i j X := by
    unfold bandCost indicator
    split <;> first | exact u.nn _ | exact le_rfl
  have left := pos a b
  have right := pos c d
  have edges := mul_nonneg hs (add_nonneg left right)
  unfold bandCost at *
  by_cases hX : X ∈ ρ ⁻¹' Icc b c
  · have outer : X ∈ ρ ⁻¹' Icc a d := ⟨ab.trans hX.1, hX.2.trans cd⟩
    rw [indicator_of_mem outer, indicator_of_mem hX, indicator_of_mem hX]
    exact le_add_of_nonneg_right edges
  rw [indicator_of_notMem hX, indicator_of_notMem hX, mul_zero, sub_zero, zero_add]
  apply mul_le_mul_of_nonneg_left _ hs
  by_cases he : X ∈ ρ ⁻¹' Icc a d
  · rw [indicator_of_mem he]
    rcases le_or_gt (ρ X) b with i | i
    · rw [indicator_of_mem (show X ∈ ρ ⁻¹' Icc a b from ⟨he.1,i⟩)]
      exact le_add_of_nonneg_right right
    · have j : c ≤ ρ X := le_of_not_gt fun h => hX ⟨i.le,h.le⟩
      rw [indicator_of_mem (show X ∈ ρ ⁻¹' Icc c d from ⟨j,he.2⟩)]
      exact le_add_of_nonneg_left left
  rw [indicator_of_notMem he]
  exact add_nonneg left right

end ArcCost
