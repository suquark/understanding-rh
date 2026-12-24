module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.PatchSpec
import RH.Tensor.Planar.PatchInitial
public import RH.Tensor.Planar.PatchBoundary
import Mathlib.Tactic.Ring

/-! The digits of the terminal coefficients use the narrow decoders.
Only the quotient and remainder read a full word of boundary labels. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (left : 2*M < L)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((L*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K L w ∧ (t i).onBoundary w) ∧
      ∀ x, (2:ℝ)^e * τ x = ∑ i, (t i).term x := by
  obtain ⟨t,tw,te,eq⟩ := wide_expand τ hs e _ b
  have widen : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := by
    have : w*s ≤ 4*(K*w) := calc
      _ ≤ w*(4*K) := Nat.mul_le_mul_left _ hsK
      _ = _ := by ring
    rw [mul_assoc 2, mul_assoc 1000, add_mul,one_mul]
    omega
  refine ⟨t,fun i => ⟨?_,(tw i).2⟩,eq⟩
  have ilo : 0 ≤ (i.val:ℤ) := by omega
  have ihi : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have small : 2*((M:ℤ)*w) ≤ (L:ℤ)*w := by
    rw [← mul_assoc]; exact_mod_cast Nat.mul_le_mul_right w left.le
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, ((tw i).mono widen).1, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, neg_mul]
    intro h₁ h₂
    exfalso
    omega

private theorem column_size {X : Piece s} (h : X.small w (197*w)) (hsK : s ≤ 4*K) :
    ∑ x : Bdy w s, |X.eval (encode x)| ≤ 2^(3000*K*w) := by
  have b (x : Bdy w s) : |X.eval (encode x)| ≤ 2^(2364*K*w) := by
    refine (Map.abs_partition_le _ _ _ _ h.1).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : X.n ≤ 12*K := X.size.trans (by omega)
    exact (Nat.mul_le_mul_left _ hn).trans (by exact le_of_eq (by ring))
  apply (Finset.sum_le_sum (fun x _ => b x)).trans
  rw [Finset.sum_const,Finset.card_univ,card_bdy,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  apply pow_le_pow_right₀ (by decide)
  rw [mul_right_comm 2 w s,← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem reassemble {l : ℕ} {x y z r : ℤ} {a b c : ℝ}
    (eq : 2^l * x = y + 2^(2*l) * z + r) (hy : (y:ℝ) = (2:ℝ)^l*a)
    (hz : (2:ℝ)^((l:ℕ):ℤ) * z = b) (hr : (2:ℝ)^(-(l:ℤ)) * r = c) :
    (x:ℝ) = a + (c+b) := by
  have e : (2:ℝ)^l * x = y + (2:ℝ)^(2*l)*z + r := by exact_mod_cast eq
  rw [hy,two_mul,pow_add] at e
  rw [←hr,←hz,zpow_neg,zpow_natCast]
  apply mul_left_cancel₀ (show (2:ℝ)^l ≠ 0 by positivity)
  rw [e,mul_add,mul_add,←mul_assoc, mul_inv_cancel₀ (by positivity)]
  ring

/-- Each leaf gives a column. A single simultaneous division produces
its coefficient, together with one quotient and one remainder at each
boundary value. Both use the same decoder of boundary words. -/
theorem Polygon.Cover.exact_expansion {N : ℕ} {P : Polygon N w s}
    (cover : ∃ d, P.Cover (2*L*w) d ∧ 2^d*(2*L*w+1) ≤ 2^w)
    (left : 2*M < L) (hw : 0 < w)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K L w ∧ (u i).onBoundary w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  obtain ⟨b,⟨I,_,t,cnt,small,test⟩,bits⟩ := cover
  have bound : Fintype.card (Bdy w s) ≤ 2^(3000*K*w) := by
    rw [card_bdy,mul_right_comm 2 w s]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have count : Fintype.card I ≤ 2^w := cnt.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bits)
  have bu : 2*(3000*K*w)+w+2 ≤ M*w := by
    rw [mul_assoc 3000,mul_assoc 12000] at *
    omega
  have orig (x) : |P.eval x| ≤ 2^(3000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (by rw [mul_assoc]; omega))
  rw [mul_assoc 2 L] at test
  obtain ⟨c,Z,R,hc,hz,hr,dec⟩ := boundary_division
    (Nat.mul_lt_mul_of_pos_right (show M < L by omega) hw)
    bu bound count P.eval (fun i x => (t i).eval (encode x)) orig
    (fun i => column_size (small i) hsK) test
  obtain ⟨J,_,u,card,hu,ey⟩ := narrow_terms (K:=K) t small cnt bits c hc
  obtain ⟨a,ba,er⟩ := edge_expansion (L:=L) hs hsK left R hr _ (.inl rfl)
  obtain ⟨b',bb,ez⟩ := edge_expansion (L:=L) hs hsK left Z hz _ (.inr rfl)
  refine ⟨_,inferInstance, Sum.elim u (Sum.elim a b'), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact Nat.add_le_add_right card _
  · rintro (i|i|i)
    · exact hu i
    · exact ba i
    · exact bb i
  · intro x
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    exact reassemble (dec x) (ey x) (ez x) (er x)


end Patch

open Patch

/-- The accuracy needed at a single window [−Lw,Lw]. -/
public def Patch.required (K L : ℕ) :=
  Polygon.request (4*K) K L (Polygon.depthBound (4*K))

/-- Width sufficient to reach one prescribed length and pay for rounding. -/
public def Patch.minWidth (K step start : ℕ) :=
  let N := 4*K
  let D := branchDenom N
  max ((start+1)*((N*N+2)*(D*step)))
    (max (powerCap (2*D*(K+Polygon.depthBound N)) (2*N)*D)
      (startExp (2*(12000*K+3)) 2 1))

public theorem Patch.Ready.expand {K L w step start : ℕ} (hp : 0 < step)
    (ge : minWidth K step start ≤ w)
    (cross : let a := Polygon.blocksAt (4*K) step w
             start ≤ a → Layer (branchDenom (4*K)) (required K L) (branchDenom (4*K)*step*a))
    (hl : 2*(12000*K+3) < L) :
    CanExpand K L w := by
  classical
  let M := 12000*K + 3
  let N := 4*K
  let D := branchDenom N
  let J := (N*N+2)*(D*step)
  have hD : 0 < D := Nat.succ_pos _
  have hJ : 0 < J := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hD hp)
  unfold minWidth at ge
  obtain ⟨size,b1,b2⟩ := (max_le_iff.mp ge).imp_right max_le_iff.mp
  have low : J ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans size
  have hw : 1 ≤ w := hJ.trans_le low
  have k0 : start ≤ Polygon.blocksAt N step w :=
    (Nat.le_succ start).trans ((Nat.le_div_iff_mul_le hJ).mpr size)
  have trees : (w*(K+Polygon.depthBound N)+1)^(2*N) ≤ 2^(w/D) := by
    have g := powerCap_bound (D:=2*D*(K+Polygon.depthBound N)) (t:=2*N)
      ((Nat.le_div_iff_mul_le hD).mpr b1)
    refine (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) _).trans g.2
    rw [← mul_assoc,mul_comm (w/D)]
    have hw' : D ≤ w := by simpa using (Nat.le_div_iff_mul_le hD).mp g.1
    exact Nat.mul_le_mul_right _ (div_lower w D hD hw')
  have straighten := Polygon.straighten N K L w step hp (cross k0) low trees
  have grow := exp_bound (2*M) 2 1 (by decide) b2
  change 2*M < L at hl
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  obtain ⟨J,_,u,hc,hu,eq⟩ := Polygon.Cover.exact_expansion (straighten s hs hsK P hp) hl hw hp hs hsK hm
  let σ := (Fintype.equivFin J).symm
  refine ⟨_, fun i => u (σ i), hc.trans ?_, fun i => (hu _).1, fun x => ?_⟩
  · rw [Nat.div_one, mul_assoc] at grow
    calc
      _ ≤ 2^w + 2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ, mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · by_cases hx : ∀ i, Fits w (x i)
    · let y : Bdy w s := fun i => (⟨(x i).1, (hx i).1⟩,⟨(x i).2,(hx i).2⟩)
      change (G.partition r leg (encode y) : ℝ) = _
      rw [← pe,eq]
      exact (σ.sum_comp (fun i => (u i).term y)).symm
    have z : G.partition r leg x = 0 := by
      unfold Map.partition
      apply finsum_eq_zero_of_forall_eq_zero
      intro a
      apply ite_eq_right
      intro h
      apply hx
      intro i
      rw [← h.leg i]
      exact ⟨(hr _).fst _ _, (hr _).snd _ _⟩
    rw [z,Int.cast_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [(hu (σ i)).2 x hx,Int.cast_zero,mul_zero]).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
