module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.PatchRoute
public import RH.Finite.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Straightening

We use one crossing table throughout the recursion. A branch carries its
accumulated power of two. If the exponent is too large or too small, the
exact integer table on that branch already agrees with zero at the required
precision. Only the other branches need a crossing replacement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ z : ℤ, x = (2:ℝ)^k * z

section
variable {k l : ℤ} {x y : ℝ}

theorem Below.mono (h : Below k x) (e : k ≤ l) : Below l x :=
  le_trans h (zpow_le_zpow_right₀ (by norm_num) e)

theorem Below.zero (k) : Below k 0 := by unfold Below; rw [abs_zero]; exact zpow_nonneg (by norm_num) _
theorem Below.pow (k) : Below k ((2:ℝ)^k) :=
  (abs_of_nonneg (zpow_nonneg (by norm_num) _)).le

theorem Below.int {n : ℕ} {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below, zpow_natCast]
  exact_mod_cast h

theorem Below.neg (h : Below k x) : Below k (-x) := by rwa [Below,abs_neg]

theorem Below.add (h : Below k x) (j : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add h j)

theorem Below.sub (h : Below k x) (j : Below k y) : Below (k+1) (x-y) := h.add j.neg

theorem Below.mul (h : Below k x) (j : Below l y) : Below (k+l) (x*y) := by
  rw [Below, abs_mul, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]
  exact mul_le_mul h j (abs_nonneg _) (zpow_nonneg (by norm_num) _)

theorem Below.sum {I : Type} [Fintype I] {f : I → ℝ}
    (h : ∀ i, Below k (f i)) {n : ℕ} (hc : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast]
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℝ)^k) (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (zpow_nonneg (by norm_num) _)

theorem Above.zero (k) : Above k 0 := ⟨0, by simp⟩
theorem Above.pow (k) : Above k ((2:ℝ)^k) := ⟨1, by simp⟩
theorem Above.int (z : ℤ) : Above 0 z := ⟨z, by simp⟩

theorem Above.mono (h : Above k x) (e : l ≤ k) : Above l x := by
  obtain ⟨z,rfl⟩ := h
  let n := (k-l).toNat
  refine ⟨2^n*z, ?_⟩
  conv => lhs; rw [show k = l + n by omega]
  simp [zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), mul_assoc]

theorem Above.add (h : Above k x) (j : Above k y) : Above k (x+y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a+b, by rw [Int.cast_add,mul_add]⟩

theorem Above.sub (h : Above k x) (j : Above k y) : Above k (x-y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a-b, by rw [Int.cast_sub,mul_sub]⟩

theorem Above.mul (h : Above k x) (j : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  exact ⟨a*b, by rw [Int.cast_mul, mul_mul_mul_comm,
    zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num)]⟩

theorem Above.sum {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, Above k (f i)) :
    Above k (∑ i, f i) := by
  choose z e using h
  exact ⟨∑ i, z i, by simp [e,Finset.mul_sum]⟩

theorem strip (h : Above k x) {n : ℕ} (b : Below (k+n) x) :
    ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  rw [Below, abs_mul, abs_of_pos p, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num),
    zpow_natCast] at b
  exact_mod_cast le_of_mul_le_mul_left b p

end

def Almost (m : ℕ) (x y : ℝ) : Prop :=
  ∃ z, Above m z ∧ Below (-(m:ℤ)) (x-y-z)

namespace Almost
variable {m n : ℕ} {x y : ℝ}

theorem refl (m x) : Almost m x x :=
  ⟨0, Above.zero _, by rw [sub_self, sub_zero]; exact Below.zero _⟩

theorem mono (h : Almost m x y) (e : n ≤ m) : Almost n x y := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a.mono (by omega),b.mono (by omega)⟩

theorem trans {z} (h : Almost (m+1) x y) (j : Almost (m+1) y z) :
    Almost m x z := by
  obtain ⟨u,a,b⟩ := h
  obtain ⟨v,c,d⟩ := j
  refine ⟨u+v,(a.add c).mono (by omega),?_⟩
  rw [show x-z-(u+v) = (x-y-u)+(y-z-v) by ring]
  exact (b.add d).mono (by omega)

theorem scale (h : Almost m x y) {z : ℝ} {k : ℕ}
    (a : Above (-(k:ℤ)) z) (b : Below k z) (e : k+n ≤ m) :
    Almost n (z*x) (z*y) := by
  obtain ⟨u,c,d⟩ := h
  refine ⟨z*u,(a.mul c).mono (by omega),?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (b.mul d).mono (by omega)

theorem sum {I : Type} [Fintype I] {f g : I → ℝ} (h : ∀ i, Almost m (f i) (g i))
    {k : ℕ} (hc : Fintype.card I ≤ 2^k) (e : k+n ≤ m) :
    Almost n (∑ i, f i) (∑ i, g i) := by
  choose z a b using h
  refine ⟨∑ i, z i, (Above.sum a).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Below.sum b hc).mono (by omega)

end Almost

theorem div_lower (w D : ℕ) (hD : 0 < D) (hw : D ≤ w) :
    w ≤ (2*D)*(w/D) := by
  rw [mul_assoc,mul_comm D]
  have h : D ≤ w/D*D := Nat.le_mul_of_pos_left _ (Nat.div_pos hw hD)
  have := Nat.lt_div_mul_add (a := w) hD
  omega

/-- At length w the available exponent is ⌊w/D⌋.
    A linear bound needs just the degree-one case of powerCap. -/
def startExp (a b D : ℕ) := powerCap (a*(2*D)+b) 1 * D

theorem exp_bound (a b D : ℕ) (hD : 0 < D) {w : ℕ} (hw : startExp a b D ≤ w) :
    a*w+b ≤ 2^(w/D) := by
  obtain ⟨hn,bound⟩ := powerCap_bound (D := a*(2*D)+b) (t := 1) ((Nat.le_div_iff_mul_le hD).mpr hw)
  rw [pow_one] at bound
  have hw' : D ≤ w := by simpa using (Nat.le_div_iff_mul_le hD).mp hn
  calc
    _ ≤ a*((2*D)*(w/D)) + b*(w/D) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (div_lower w D hD hw')) (Nat.le_mul_of_pos_right _ hn)
    _ = w/D*(a*(2*D)+b) := by ring
    _ ≤ _ := (Nat.le_succ _).trans bound

/-! ### One requested precision, irrespective of coefficient height -/
open Crossing

abbrev value {k} (t : Term k) (a b c d : Label k) :=
  (2:ℝ)^t.e * (t.contract a b c d : ℝ)

/-- One crossing table. The shifts can be any integers. -/
def Layer (D R k : ℕ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → Term k),
    r ≤ 2^(2*(k/D)) ∧ (∀ i, EntryBits (t i) 0) ∧
    ∀ a b c d, Almost (R*k) (if a=c ∧ b=d then 1 else 0)
      (∑ i, value (t i) a b c d)

namespace Polygon

open Crossing

variable {N w s k C : ℕ} {e : ℤ}

def Approx (P : Polygon N w s) (n d : ℕ) (e : ℤ := 0) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small w (1000*w)) ∧
    ∀ x, Almost n ((2:ℝ)^e * (P.eval x : ℝ)) (∑ i, (t i).term x)

variable {P : Polygon N w s}

/-- A shift outside the relevant interval costs no terms. -/
theorem Approx.zero {n d : ℕ} (h : ∀ x, Almost n ((2:ℝ)^e * (P.eval x : ℝ)) 0) :
    P.Approx n d e :=
  ⟨Empty, inferInstance, Empty.elim, by simp, fun i => i.elim,
    fun x => by simpa using h x⟩

theorem Approx.combine {n m d₁ d₂ r : ℕ}
    (a : Fin r → ℤ) (Q : Fin r → Polygon N w s) (ha : ∀ i, (Q i).Approx m d₂ (a i))
    (hp : ∀ x, Almost (n+1) ((2:ℝ)^e * (P.eval x : ℝ))
      (∑ i, (2:ℝ)^(a i) * ((Q i).eval x : ℝ)))
    (hr : r ≤ 2^d₁) (hm : d₁ + (n+1) ≤ m) :
    P.Approx n (d₁+d₂) e := by
  choose I fin t hc ht ha using ha
  refine ⟨Sigma I, inferInstance, fun p => t p.1 p.2, ?_, fun p => ht p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
  · apply (hp x).trans
    rw [Fintype.sum_sigma]
    exact Almost.sum (fun i => ha i x) (k := d₁) (by simpa) hm

theorem Spot.approx (spot : P.Spot k) (hP : P.Small C) (hk : 4*k ≤ w)
    {r prec n m d₁ d₂ : ℕ}
    (t : Fin r → Term k) (ht : ∀ i, EntryBits (t i) 0)
    (htest : ∀ z, Almost prec (spot.test z)
      (∑ i, (2:ℝ)^(t i).e * (spot.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C+1) → Q.energy + 2*k ≤ P.energy → ∀ a, Q.Approx m d₂ a)
    (hr : r ≤ 2^d₁)
    (hp : C*w + (C*w + n + (n+1)) ≤ prec)
    (hm : d₁ + (n+1) ≤ m) :
    P.Approx n (d₁+d₂) e := by
  by_cases large : (n:ℤ) ≤ e
  · refine Approx.zero fun x => ⟨(2:ℝ)^e * (P.eval x : ℝ), ?_, by simp [Below.zero]⟩
    exact ((Above.pow e).mul (Above.int _)).mono (by omega)
  by_cases small : e ≤ - ((C*w + n : ℕ):ℤ)
  · refine Approx.zero fun x => ⟨0, Above.zero _, ?_⟩
    rw [sub_zero, sub_zero]
    exact ((Below.pow e).mul (Below.int (hP.eval_bound x))).mono (by omega)
  choose Q hQ he eq using fun i => spot.child (t i) hk hP (ht i)
  refine Approx.combine (fun i => e+(t i).e) Q
    (fun i => ih _ (hQ i) (he i) _) ?_ hr hm
  intro x
  simp only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), mul_assoc, ← Finset.mul_sum]
  refine Almost.scale (k := C*w + n) ?_ ((Above.pow e).mono (by omega))
    ((Below.pow e).mono (by omega)) le_rfl
  rw [spot.eval_test]
  simp only [eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))]
  refine Almost.sum (fun y => ?_) hP.card le_rfl
  have hb : |spot.kernel (x,y)| ≤ 2^0 := by
    rw [pow_zero]
    unfold Spot.kernel
    split
    · exact hP.weight _
    · rw [abs_zero]; positivity
  simp only [mul_left_comm _ (spot.kernel (x,y) : ℝ), ← Finset.mul_sum]
  exact (htest _).scale ((Above.int _).mono (by omega)) (Below.int (n:=0) hb) (by simpa using hp)

/-- Count the two ends of each strand, including both ends of a loop. -/
private theorem energy_le (hP : P.Small C) : P.energy ≤ energyFactor N * w := by
  let W := P.web
  have ends (e : Edge N) : ∑ i ∈ Finset.range N, inc i e = 2 := by
    simp [inc, Finset.sum_add_distrib, e.lt, e.le.trans_lt e.lt]
  have load : (∑ e, W.d e) * 2 ≤ N * (32*w) := calc
    _ = ∑ i ∈ Finset.range N, W.cost (inc i) := by
      unfold Web.cost
      rw [Finset.sum_comm (s := Finset.range N)]
      simp_rw [← Finset.mul_sum, ends, Finset.sum_mul]
    _ ≤ ∑ _i ∈ Finset.range N, 32*w := Finset.sum_le_sum fun _ _ => hP.load _
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have cap (e : Edge N) : 4 * potential e ≤ N*N := by
    unfold potential
    rw [← mul_assoc]
    simpa only [Nat.add_sub_of_le ((Nat.sub_le e.tgt e.src).trans e.lt.le), sq] using
      four_mul_le_sq_add (e.tgt - e.src) (N - (e.tgt - e.src))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  change 8 * (∑ e, W.d e * potential e) ≤ _
  calc
    _ = ∑ e, W.d e * 2 * (4 * potential e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ e, W.d e * 2 * (N*N) := Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (cap e)
    _ = (∑ e, W.d e) * 2 * (N*N) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ N * (32*w) * (N*N) := Nat.mul_le_mul_right _ load
    _ = _ := by unfold energyFactor; ring

/-- A single precision independent of the coefficient tables. -/
def request (N C A depth : ℕ) :=
  (2*C + 2*A + 1 + 4*depth) * (2*(N*N+2))

/-- The cost of a leaf is w/D bits. Each level adds at most 2*(k/D).
    Energy is used only to bound the number of levels. -/
private theorem potential (N D k depth : ℕ) :
    ∀ (C A L w : ℕ), Layer D L k → request N C A depth ≤ L →
      0 < w → (N*N+2)*k ≤ w → w ≤ 2*(N*N+2)*k →
      (w*(C+depth)+1)^(2*N) ≤ 2^(w/D) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C →
        P.energy < depth * (2*k) →
        ∀ e, P.Approx (A*w) (2*(k/D)*depth + w/D) e := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A L w cross plen hwpos size span grow
    let F := N*N+2
    have child := ih (C+1) (A+1) L w cross (by
      rw [request, show 2*(C+1)+2*(A+1)+1+4*depth = 2*C+2*A+1+4*(depth+1) by omega]
      exact plen) hwpos size span (by
        rw [show C+1+depth = C+(depth+1) by omega]
        exact grow)
    intro s hs hsN P hP hen e
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k (Nat.le_add_right ..)).trans size
      obtain ⟨I,iI,T,hc,hT,eq⟩ :=
        DirectTree.terminal_exact hP hkN hs hsN plan e
      refine ⟨I,iI,T,hc.trans ?_,fun i => (hT i).mono (by omega),
        fun x => by rw [← eq]; exact Almost.refl ..⟩
      refine le_trans ?_ (grow.trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
      have c : w*C+1 ≤ w*(C+(depth+1))+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      exact (Nat.pow_le_pow_left c _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨S⟩ := spot plan
    have four : 4 ≤ N := by
      have := S.q.ab; have := S.q.bc; have := S.q.cd; have := S.q.bound; omega
    have hk : 4*k ≤ w := (Nat.mul_le_mul_right k
      (four.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < N)).trans (Nat.le_add_right _ 2)))).trans size
    obtain ⟨r,t,hr,ht,test⟩ := cross
    have kd : k/D ≤ k := Nat.div_le_self ..
    rw [Nat.mul_succ,add_comm (2*(k/D)*depth),add_assoc]
    refine S.approx hP hk (prec := L*k) (m := (A+1)*w)
      (d₂ := 2*(k/D)*depth+w/D) t ht ?_ ?_ hr ?_ ?_
    · intro z
      rw [Spot.test]
      push_cast
      exact test (S.a z) (S.b z) (S.c z) (S.d z)
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · calc
        _ ≤ (2*C+2*A+1)*w := by
          simp only [add_mul, mul_assoc, one_mul]
          omega
        _ ≤ (2*C+2*A+1)*(2*F*k) := Nat.mul_le_mul_left _ span
        _ ≤ L*k := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans plen)
    · rw [add_mul A, one_mul]
      omega

def depthBound (N : ℕ) := energyFactor N*(N*N+2)+1

/-- Use the largest whole number of requested blocks that fits the width.
The denominator of the approximation is independent of the block size. -/
def blocksAt (N step w : ℕ) :=
  w/((N*N+2)*(branchDenom N*step))

theorem straighten (N C A w step : ℕ) (hp : 0 < step)
    (cross : Layer (branchDenom N) (request N C A (depthBound N))
      (branchDenom N*step * blocksAt N step w))
    (hw : (N*N+2)*(branchDenom N*step) ≤ w)
    (grow : (w*(C+depthBound N)+1)^(2*N) ≤ 2^(w/branchDenom N)) :
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.Approx (A*w) w := by
  let D := branchDenom N
  let period := D*step
  have hp' : 0 < period := Nat.mul_pos (Nat.succ_pos _) hp
  let J := (N*N+2)*period
  have hJ : 0 < J := Nat.mul_pos (Nat.succ_pos _) hp'
  let cap := energyFactor N
  let k := period*(w/J)
  have size : (N*N+2)*k ≤ w := by
    unfold k
    rw [← Nat.mul_assoc]
    exact Nat.mul_div_le ..
  have span : w ≤ (N*N+2)*(2*k) := by
    rw [mul_left_comm,show (N*N+2)*k = J*(w/J) from (mul_assoc ..).symm,← mul_assoc]
    exact div_lower w J hJ hw
  have hk : 0 < k := Nat.mul_pos hp' (Nat.div_pos hw hJ)
  have h := potential N D k (depthBound N) C A _ w cross le_rfl
    (hJ.trans_le hw) size (by rw [mul_assoc, mul_left_comm]; exact span) grow
  intro s hs hsN P hP
  have init : P.energy ≤ cap*w := energy_le hP
  have he : P.energy < depthBound N * (2*k) := calc
    _ ≤ cap*w := init
    _ ≤ cap*(N*N+2)*(2*k) := by rw [mul_assoc cap]; exact Nat.mul_le_mul_left _ span
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
  obtain ⟨I,fi,t,cnt,good,eq⟩ := h s hs hsN P hP he 0
  refine ⟨I,fi,t,cnt.trans (Nat.pow_le_pow_right (by decide) ?_),good,eq⟩
  -- At most depthBound crossings, each with at most 2^(2*(k/D)) children.
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D from Nat.succ_pos _)
  have hk2 := (Nat.mul_le_mul_right k (show 2 ≤ N*N+2 by omega)).trans size
  change (2*(k/D)*(cap*(N*N+2)+1) + w/D)*D ≤ w*(2*cap+2)
  calc
    _ = 2*cap*((N*N+2)*(k/D*D)) + 2*(k/D*D) + w/D*D := by ring
    _ ≤ 2*cap*w + w + w := by
      have bound : (N*N+2)*(k/D*D) ≤ w :=
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self k D)).trans size
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ bound)
        ((Nat.mul_le_mul_left _ (Nat.div_mul_le_self k D)).trans hk2)) (Nat.div_mul_le_self w D)
    _ = _ := by ring

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
