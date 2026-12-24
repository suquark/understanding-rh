module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.PatchRoute
public import RH.Finite.Growth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer tests on the exposed boundary

Cutting a crossing pulls a given boundary form back to the four
cut ends. At each vertex of the replacement tree we use the same
boundary form. Only the final list of terminal tables needs a
division with remainder.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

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

open Crossing

abbrev Four (k : ℕ) := (Label k × Label k) × (Label k × Label k)
def crossing {k : ℕ} (z : Four k) : ℤ := if z.1.1=z.1.2 ∧ z.2.1=z.2.2 then 1 else 0
def side {k : ℕ} (t : Term k) (z : Four k) := t.contract z.1.1 z.2.1 z.1.2 z.2.2

/-- The list is fixed before the boundary form. The second inequality
pays for the digits of the final division, once per terminal table. -/
def Layer (D R k : ℕ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → Term k), r ≤ 2^(k/D) ∧
    (R+R+15)*k+1 ≤ 2^(k/D) ∧ (∀ i, EntryBits (t i) 0) ∧
    ∀ g : Four k → ℤ, (∀ i, |g i| ≤ 2^((R+R+8)*k)) →
      (∀ j, ∑ i, g i * side (t j) i = 0) → ∑ i, g i * crossing i = 0

namespace Polygon
open Finset

variable {N w s k C : ℕ} {P : Polygon N w s}

/-- The terminal tables suffice for all bounded integer forms on
the full exposed boundary. Their powers of two are immaterial. -/
def Cover (P : Polygon N w s) (a b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^b ∧ (∀ i, (t i).small w (197*w)) ∧
    ∀ f : Bdy w s → ℤ, (∀ x, |f x| ≤ 2^a) →
      (∀ i, ∑ x, f x * (t i).eval (encode x) = 0) → ∑ x, f x * P.eval x = 0

lemma cover_leaf {I : Type} [Fintype I] (t : I → Piece s)
    (eq : ∀ x, (P.eval x:ℝ) = ∑ i, (t i).term x)
    (f : Bdy w s → ℤ) (kill : ∀ i, ∑ x, f x * (t i).eval (encode x) = 0) :
    ∑ x, f x * P.eval x = 0 := by
  suffices ∑ x, (f x:ℝ) * P.eval x = 0 by exact_mod_cast this
  simp_rw [eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp only [Piece.term, mul_left_comm _ ((2:ℝ)^(t i).e), ← Finset.mul_sum]
  have h : ∑ x, (f x:ℝ) * (t i).eval (encode x) = 0 := by exact_mod_cast kill i
  rw [h,mul_zero]

namespace Spot
variable (S : P.Spot k)
def ends (z : P.All.el) : Four k := ((S.a z,S.c z),(S.b z,S.d z))

/-- Pull a form on the whole boundary back through the fixed remainder
of this network to the four ends of the crossing. -/
def pull (f : Bdy w s → ℤ) (i : Four k) : ℤ :=
  ∑ x : Bdy w s, ∑ y : P.Ω.el, if S.ends (x,y) = i then f x * S.kernel (x,y) else 0

lemma pull_value (f : Bdy w s → ℤ) (v : Four k → ℤ) :
    (∑ i, S.pull f i * v i) =
    ∑ x, f x * ∑ y : P.Ω.el, S.kernel (x,y) * v (S.ends (x,y)) := by
  simp only [pull,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_mul,mul_assoc]

lemma pull_bound (hp : P.Small C) {a : ℕ} (f : Bdy w s → ℤ) (hf : ∀ x, |f x| ≤ 2^a)
    (i : Four k) : |S.pull f i| ≤ 2^(2*w*s+C*w+a) := by
  have localBound (x : Bdy w s) :
      |∑ y : P.Ω.el, if S.ends (x,y) = i then f x * S.kernel (x,y) else 0| ≤ 2^(C*w+a) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    refine (Finset.sum_le_sum (g:=fun _ => (2:ℤ)^a) ?_).trans ?_
    · intro y _
      split
      · rw [abs_mul]
        have k0 : |S.kernel (x,y)| ≤ 1 := by
          unfold Spot.kernel
          split
          · exact hp.weight _
          · simp
        exact (mul_le_of_le_one_right (abs_nonneg _) k0).trans (hf x)
      · simp
    · rw [sum_const,card_univ,nsmul_eq_mul,pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.card) (by positivity)
  unfold pull
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (s:=(univ : Finset (Bdy w s))) (fun x _ => localBound x)).trans
  rw [sum_const,card_univ,card_bdy,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.add_assoc,← pow_add]

include S in
theorem cover (hp : P.Small C) (hk : 4*k ≤ w) {D R a b : ℕ} (cross : Layer D R k)
    (room : 2*w*s+C*w+a ≤ (R+R+8)*k)
    (ih : ∀ Q : Polygon N w s, Q.Small (C+1) → Q.energy+2*k ≤ P.energy →
      Q.Cover a b) : P.Cover a (k/D+b) := by
  obtain ⟨r,t,hr,_,ht,van⟩ := cross
  choose Q hQ he val using fun j => S.child (t j) hk hp (ht j)
  choose I fi u hc hu kill using fun j => ih (Q j) (hQ j) (he j)
  refine ⟨Sigma I,inferInstance,fun z => u z.1 z.2,?_,fun z => hu z.1 z.2,?_⟩
  · rw [Fintype.card_sigma]
    apply (sum_le_sum (fun j _ => hc j)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hr
  intro f hf zero
  have e := van (S.pull f)
    (fun i => (S.pull_bound hp f hf i).trans (pow_le_pow_right₀ (by decide) room))
  rw [S.pull_value] at e
  simp_rw [S.eval_test]
  apply e
  intro j
  rw [S.pull_value]
  have h := kill j f hf (fun i => zero ⟨j,i⟩)
  simp_rw [val j] at h
  exact h

end Spot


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

/-- Budget for the original form and a pullback at any depth. -/
def request (N C A depth : ℕ) :=
  (2*A + 2*N + C + depth + 1) * (2*(N*N+2))

theorem room {A L depth : ℕ} (plen : request N C A depth ≤ L)
    (span : w ≤ 2*(N*N+2)*k) (hs : s ≤ N) :
    2*w*s+C*w+2*A*w ≤ L*k := by
  rw [mul_right_comm 2 w s,← add_mul,← add_mul]
  have ht : 2*s + C + 2*A ≤ 2*A+2*N+C+depth+1 := by omega
  exact (Nat.mul_le_mul ht span).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right k plen)

private theorem potential (N D k depth : ℕ) :
    ∀ (C A L w : ℕ), Layer D L k → request N C A depth ≤ L →
      0 < w → (N*N+2)*k ≤ w → w ≤ 2*(N*N+2)*k →
      (w*(C+depth)+1)^(2*N) ≤ 2^(w/D) →
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C →
        P.energy < depth * (2*k) →
        P.Cover (2*A*w) ((k/D)*depth+w/D) := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    intro C A L w cross plen hwpos size span grow
    have child := ih (C+1) A L w cross (by
      rw [request,show 2*A+2*N+(C+1)+depth+1=2*A+2*N+C+(depth+1)+1 by omega]
      exact plen) hwpos size span (by
        rw [show C+1+depth = C+(depth+1) by omega]
        exact grow)
    intro s hs hsN P hP hen
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N*N)*k ≤ w :=
        (Nat.mul_le_mul_right k (Nat.le_add_right ..)).trans size
      obtain ⟨I,iI,T,hc,hT,eq⟩ :=
        DirectTree.terminal_exact hP hkN hs hsN plan 0
      simp only [zpow_zero,one_mul] at eq
      refine ⟨I,iI,T,hc.trans ?_,hT,fun f _ => cover_leaf T eq f⟩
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
    rw [Nat.mul_succ,add_comm (k/D*depth),add_assoc]
    apply S.cover hP hk cross
    · exact (room plen span hsN).trans (Nat.mul_le_mul_right _ (by omega))
    · intro Q hQ he
      apply child s hs hsN Q hQ
      rw [Nat.succ_mul] at hen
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
      ∀ P : Polygon N w s, P.Small C →
        ∃ d : ℕ, P.Cover (2*A*w) d ∧ 2^d * (2*A*w+1) ≤ 2^w := by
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
  refine ⟨_,h s hs hsN P hP he,?_⟩
  have span' : w ≤ 2*(N*N+2)*k := by rw [mul_assoc,mul_left_comm]; exact span
  have digits : 2*A*w+1 ≤ 2^(k/D) := by
    obtain ⟨_,_,_,enough,_⟩ := cross
    apply Nat.le_trans _ enough
    have z := room (C:=C) (A:=A) (depth:=depthBound N) le_rfl span' hsN
    exact Nat.add_le_add_right ((Nat.le_add_left _ _).trans (z.trans (Nat.mul_le_mul_right k (by omega)))) _
  refine (Nat.mul_le_mul_left _ digits).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have rate : k/D*depthBound N+w/D+k/D ≤ 2*(k/D)*depthBound N+w/D := by
    have hh := Nat.le_mul_of_pos_right (k/D) (show 0 < depthBound N from Nat.succ_pos _)
    rw [mul_assoc]
    omega
  apply rate.trans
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
