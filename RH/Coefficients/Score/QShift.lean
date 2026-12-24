module
public import RH.Coefficients.Score.ShiftBox
import RH.Prices.Views.Pure
import Mathlib.Tactic.Linarith

/-! Lower a tap exponent by pq, or raise a row exponent by pq.
In either operation the old tap degree increases by q. The row end
does not see the tap exponent n. Its sum stops because the source
entry already vanishes when the row exponent exceeds n. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open OAI.NumberTheory.Transcendence Tensor
open Filter Graded Panel PriceDescent.Window Finsupp
open scoped Classical
variable {K L X I R : Type} [Field K] [CommRing R] [Finite L] [Finite X] [Finite I]
    {Ω : Type*} {G : Filter Ω} {v : AbsoluteValue K ℝ}

def powerReq (i j : I) (p : ℕ) (d : Deg X I) (q : ℕ) : Deg X I :=
  (d.1,d.2 - single i (p*q) + single j q)

def rowReq (x : X) (j : I) (p : ℕ) (d : Deg X I) (q : ℕ) : Deg X I :=
  (d.1 + single x (p*q),d.2 + single j q)

private def pick (j : I) (u d : Deg X I) : ℕ := u.2 j - d.2 j

private lemma mem {p q n : ℕ} (hp : 0 < p) :
    q ∈ Finset.range (n / p + 1) ↔ p*q ≤ n := by
  rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp,mul_comm]

omit [Field K] [Finite L] in
private lemma held {a : Graded K L X I} {j : I} {s : Plane}
    {u d : Deg X I × Deg X I}
    (h : (a.degreeView.prod a.degreeView).rel s u d) (e : s = a.tap j) :
    pick j u.1 u.2 = pick j d.1 d.2 := by
  unfold pick
  exact congrArg₂ Nat.sub (h.1.2 j e) (h.2.2 j e)

variable (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    (φ : R →+* K) (hint : ∀ x, v (φ x) ≤ 1)
    (a : Graded K L X I) (f : L → Deg X I → K) {p : ℕ} (hp : 0 < p)
    (i j : I) (ne : i ≠ j) (m : ℕ → ℕ → R)

include hv hint hp ne in
lemma lower (site : a.tap i = a.tap j)
    (sum : ∀ l d, f l d = ∑ q ∈ Finset.range (d.2 i / p + 1),
      a.coeff l (powerReq i j p d q) * φ (m (d.2 i) q))
    (hs : ∀ q, a.score (0,single i (p*q)) ≤ a.score (0,single j q)) :
    F.graded (replace a f) ≤ F.graded a := by
  refine branch F hv φ hint a f (powerReq i j p) (pick j)
    (fun d q => if p*q ≤ d.2 i then m (d.2 i) q else 0)
    (fun d => Finset.range (d.2 i / p + 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro d q
    simp [powerReq,pick,ne]
  · intro s u d h
    have same := (a.degreeView_rel s u.2 d.2).mp h.2
    refine ⟨h.2.1,?_⟩
    intro k e
    simp only [powerReq,Finsupp.add_apply,tsub_apply,single_apply,same.2 k e]
    by_cases hi : i = k
    · subst k
      rw [held h (e.trans site)]
    by_cases hj : j = k
    · subst k
      rw [held h e]
    simp [hi,hj]
  · apply View.Has.pure (s := a.tap j)
    intro u d h
    have same := (a.degreeView_rel (a.tap j) u.2 d.2).mp h.2
    dsimp only
    rw [held h rfl,same.2 i site.symm]
  · intro l d q h
    rw [mem hp]
    by_contra no
    simp [no] at h
  · intro l d
    rw [sum]
    exact Finset.sum_congr rfl fun q h => by rw [ite_eq_left ((mem hp).mp h)]
  · intro d q h
    have le : single i (p*q) ≤ d.2 := single_le_iff.mpr ((mem hp).mp h)
    have eq : powerReq i j p d q + (0,single i (p*q)) = d + (0,single j q) := by
      apply Prod.ext
      · rfl
      change d.2 - _ + _ + _ = _
      rw [add_right_comm,tsub_add_cancel_of_le le]
      rfl
    have ee := congrArg a.score eq
    rw [map_add,map_add] at ee
    linarith only [ee,hs q]

include hv hint hp ne in
lemma raiseRow (x : X) (site : a.row x = a.tap j)
    (nz : ∀ l d, a.coeff l d ≠ 0 → d.1 x ≤ d.2 i)
    (sum : ∀ l d, f l d = ∑ q ∈ Finset.range (d.2 i / p + 1),
      a.coeff l (rowReq x j p d q) * φ (m (d.1 x) q))
    (hs : ∀ q, 0 ≤ a.score (single x (p*q),single j q)) :
    F.graded (replace a f) ≤ F.graded a := by
  refine branch F hv φ hint a f (rowReq x j p) (pick j)
    (fun d q => m (d.1 x) q)
    (fun d => Finset.range (d.2 i / p + 1)) ?_ ?_ ?_ ?_ sum ?_
  · intro d q
    simp [rowReq,pick]
  · intro s u d h
    have same := (a.degreeView_rel s u.2 d.2).mp h.2
    constructor
    · intro k e
      simp only [rowReq,Finsupp.add_apply,single_apply,same.1 k e]
      by_cases hk : x = k
      · subst k
        rw [held h (e.trans site)]
      simp [hk]
    · intro k e
      simp only [rowReq,Finsupp.add_apply,single_apply,same.2 k e]
      by_cases hk : j = k
      · subst k
        rw [held h e]
      simp [hk]
  · apply View.Has.pure (s := a.tap j)
    intro u d h
    have same := (a.degreeView_rel (a.tap j) u.2 d.2).mp h.2
    dsimp only
    rw [held h rfl,same.1 x site.symm]
  · intro l d q h
    have le := nz l (rowReq x j p d q) (left_ne_zero_of_mul h)
    simp only [rowReq,Finsupp.add_apply,single_apply,ne.symm,ite_false,ite_true,add_zero] at le
    exact (mem hp).mpr (le_trans (Nat.le_add_left _ _) le)
  · intro d q _
    change a.score d ≤ a.score (d + (single x (p*q),single j q))
    rw [map_add]
    exact le_add_of_nonneg_right (hs q)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
