module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.PatchSpec
import RH.Tensor.Planar.PatchInitial
public import RH.Tensor.Planar.PatchStraighten

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

The expansion uses one prescribed window and one precision.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

/-- The retained terms, multiplied by the inverse of the bottom power, are integers. -/
def residualInt {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) (l h : ℕ) :=
  2^l*x - ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, 2^(e i + l).toNat * v i

theorem residual_eval {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) (l h : ℕ) :
    (2:ℝ)^(-(l:ℤ)) * (residualInt x e v l h : ℝ) =
      (x:ℝ) - ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, (2:ℝ)^e i * (v i:ℝ) := by
  rw [residualInt, Int.cast_sub, Int.cast_sum, mul_sub, Finset.mul_sum]
  congr 1
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.property.1
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), show -(l:ℤ) + ((e i + l).toNat:ℤ) = e i by omega]

/-- In the permitted window the correction tables are computable without
the witness in the approximate equality. -/
theorem recover_edges {r y z : ℤ} {l h m : ℕ}
    (hr : (2:ℝ)^(-(l:ℤ)) * r = (2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z)
    (hy : |y| ≤ 2^m) (gap : m+1 < l+h) :
    r.bmod (2^(l+h)) = y ∧ r.bdiv (2^(l+h)) = z := by
  let A : ℕ := 2^(l+h)
  have hp : 0 < (A:ℤ) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2) (n := l+h)
  have de : r = y + (A:ℤ)*z := by
    have scale : (2:ℝ)^(-(l:ℤ)) * A = (2:ℝ)^(h:ℤ) := by
      unfold A
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), Nat.cast_add, neg_add_cancel_left]
    have re : (r:ℝ) = (y:ℝ) + (A:ℝ)*z := by
      apply mul_left_cancel₀ (show (2:ℝ)^(-(l:ℤ)) ≠ 0 from zpow_ne_zero _ (by norm_num))
      rw [mul_add, ← mul_assoc, scale, hr]
    exact_mod_cast re
  have u : (2:ℤ)^m * 2 < A := by
    rw [← pow_succ]
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) gap
  have re : r.bmod A = y := by
    rw [de, Int.add_mul_bmod_self_left]
    rw [abs_le] at hy
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  refine ⟨re, ?_⟩
  rw [Int.bmod_eq_self_sub_mul_bdiv] at re
  exact mul_left_cancel₀ hp.ne' (show (A:ℤ)*r.bdiv A = A*z by omega)

theorem balanced_edges {I : Type} [Fintype I]
    (x : ℤ) (e v : I → ℤ) {b w : ℕ}
    (hx : |x| ≤ 2^b) (hb : ∀ i, Below (e i+b) ((2:ℝ)^e i * (v i:ℝ)))
    (hc : Fintype.card I ≤ 2^w)
    (l h m : ℕ) (hm : b+w+2 ≤ m) (gap : m+1 < l+h)
    (approx : Almost (max l h) x (∑ i, (2:ℝ)^e i * (v i:ℝ))) :
    let r := residualInt x e v l h
    let y := r.bmod (2^(l+h))
    let z := r.bdiv (2^(l+h))
    |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x : ℝ) =
        (∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, (2:ℝ)^e i * (v i:ℝ)) +
        ((2:ℝ)^(-(l:ℤ)) * y + (2:ℝ)^(h:ℤ) * z) := by
  let f (i : I) := (2:ℝ)^e i * (v i:ℝ)
  have ha (i) : Above (e i) (f i) := ⟨_,rfl⟩
  let mid := ∑ i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}, f i
  change Almost _ _ (∑ i, f i) at approx
  let low (i) := if e i < -(l:ℤ) then f i else 0
  let high (i) := if (h:ℤ) < e i then f i else 0
  have sum_eq : ∑ i, f i = mid + (∑ i, low i) + ∑ i, high i := by
    have eq : mid = ∑ i, if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0 :=
      Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
        (fun i hi => ite_eq_right (fun z => hi ⟨⟨_,z⟩,rfl⟩))
        (fun i => (ite_eq_left i.property).symm)
    rw [eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold low high
    split_ifs <;> first | omega | simp
  have ma : Above (-(l:ℤ)) mid := Above.sum (fun i => (ha i).mono i.property.1)
  have mb : Below ((w:ℤ)+((h:ℤ)+b)) mid :=
    Below.sum (fun (i : {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}) => (hb i).mono (add_le_add i.property.2 le_rfl))
      ((Fintype.card_subtype_le _).trans hc)
  rw [sum_eq] at approx
  obtain ⟨u,ua,ub⟩ := approx
  let hi := u + ∑ i, high i
  let lo := (x:ℝ) - mid - hi
  have hia : Above (h:ℤ) hi := (ua.mono (by omega)).add (Above.sum (fun i => by
    unfold high
    split
    · exact (ha i).mono (by omega)
    · exact Above.zero _))
  have loa : Above (-(l:ℤ)) lo :=
    (((Above.int x).mono (by omega)).sub ma).sub (hia.mono (by omega))
  have lob : Below ((w:ℤ)+(-(l:ℤ)+b)+1) lo := by
    rw [show lo = ((x:ℝ)-(mid + (∑ i, low i) + ∑ i, high i)-u) + ∑ i, low i
        by unfold lo hi; ring]
    refine Below.add (ub.mono (by omega)) (Below.sum (fun i => ?_) hc)
    unfold low
    split
    · exact (hb i).mono (by omega)
    · exact Below.zero _
  have hib : Below ((w:ℤ)+((h:ℤ)+b)+1+1) hi := by
    rw [show hi = ((x:ℝ)-mid)-lo by unfold lo; ring]
    exact (((Below.int hx).mono (by omega)).sub mb).sub (lob.mono (by omega))
  obtain ⟨y,by',ey⟩ := strip (n := m) loa (lob.mono (by omega))
  obtain ⟨z,bz,ez⟩ := strip (n := m) hia (hib.mono (by omega))
  have ex : (x:ℝ) = mid + ((2:ℝ)^(-(l:ℤ))*y + (2:ℝ)^(h:ℤ)*z) := by
    rw [← ey, ← ez]
    unfold lo
    ring
  have cr := recover_edges ((residual_eval x e v l h).trans
    (show (x:ℝ) - mid = _ from sub_eq_of_eq_add' ex)) by' gap
  dsimp only
  rw [cr.1,cr.2]
  exact ⟨by',bz,ex⟩

variable {K M L H w s : ℕ}

theorem edge_expansion (hs : 0 < s) (hsK : s ≤ 4*K)
    (left : 2*M < L) (lh : L ≤ H)
    (τ : Bdy w s → ℤ) (b : ∀ x, |τ x| ≤ 2^(M*w))
    (e : ℤ) (he : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ t : Fin (M*w+1) → Piece s,
      (∀ i, (t i).Bounds K L H w ∧ (t i).onBoundary w) ∧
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
  have hi : 0 ≤ (H:ℤ)*w := by exact_mod_cast Nat.zero_le _
  have small : 2*((M:ℤ)*w) ≤ (L:ℤ)*w := by
    rw [← mul_assoc]; exact_mod_cast Nat.mul_le_mul_right w left.le
  have span : (L:ℤ)*w ≤ (H:ℤ)*w := by exact_mod_cast Nat.mul_le_mul_right w lh
  simp only [Nat.cast_mul] at he
  refine ⟨?_, ?_, ((tw i).mono widen).1, ?_⟩
  · rw [te, neg_mul]; omega
  · rw [te, add_mul]; omega
  · rw [te, neg_mul]
    intro h₁ h₂
    exfalso
    omega

theorem Polygon.Approx.exact_expansion {N : ℕ} {P : Polygon N w s}
    (ha : P.Approx (H*w) w) (left : 2*M < L) (lh : L ≤ H)
    (hp : P.Small K) (hs : 0 < s) (hsK : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) (gap : M*w+1 < L*w+H*w) :
    ∃ (J : Type) (_ : Fintype J) (u : J → Piece s),
      Fintype.card J ≤ 2^w + 2*(M*w+1) ∧
      (∀ i, (u i).Bounds K L H w ∧ (u i).onBoundary w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ i, (u i).term x := by
  obtain ⟨I,_,t,hc,ht,eq⟩ := ha
  simp only [zpow_zero, one_mul] at eq
  have high := Nat.mul_le_mul_right w lh
  have hx (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (hp.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  have hb i (x : Bdy w s) :
      Below ((t i).e + ((12000*K*w : ℕ) : ℤ)) ((t i).term x) := by
    refine (Below.pow (t i).e).mul (Below.int ?_)
    refine (Map.abs_partition_le _ _ _ _ (ht i).1).trans (pow_le_pow_right₀ (by decide) ?_)
    rw [Nat.card_fin]
    have hn : (t i).n ≤ 12*K := (t i).size.trans (by omega)
    exact (Nat.mul_le_mul_left (1000*w) hn).trans (by exact le_of_eq (by ring))
  let r (x : Bdy w s) := residualInt (P.eval x) (fun i => (t i).e)
    (fun i => (t i).eval (encode x)) (L*w) (H*w)
  let y (x) := (r x).bmod (2^(L*w+H*w))
  let z (x) := (r x).bdiv (2^(L*w+H*w))
  have recov (x) := balanced_edges (P.eval x) (fun i => (t i).e)
    (fun i => (t i).eval (encode x)) (hx x) (fun i => hb i x) hc (L*w) (H*w) (M*w) hm gap (by rw [max_eq_right high]; exact eq x)
  have hy (x) : |y x| ≤ 2^(M*w) := (recov x).1
  have hz (x) : |z x| ≤ 2^(M*w) := (recov x).2.1
  obtain ⟨a,ba,ey⟩ := edge_expansion (L := L) (H := H) hs hsK left lh y hy _ (.inl rfl)
  obtain ⟨b,bb,ez⟩ := edge_expansion (L := L) (H := H) hs hsK left lh z hz _ (.inr rfl)
  let R := {i : I // -((L*w : ℕ) : ℤ) ≤ (t i).e ∧ (t i).e ≤ ((H*w : ℕ) : ℤ)}
  refine ⟨_, inferInstance, Sum.elim (fun i : R => t i) (Sum.elim a b), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact add_le_add ((Fintype.card_subtype_le _).trans hc) le_rfl
  · rintro (i|i|i)
    · change (t i).Bounds K L H w ∧ (t i).onBoundary w
      refine ⟨?_,(ht i).2⟩
      have mem := i.property
      simp only [Nat.cast_mul] at mem
      refine ⟨by rw [neg_mul]; exact mem.1, mem.2.trans ?_, ((ht i).mono ?_).1, fun _ _ => (ht i).1⟩
      · exact_mod_cast Nat.mul_le_mul_right w (Nat.le_add_right H H)
      · exact Nat.mul_le_mul_right _ (by omega)
    · exact ba i
    · exact bb i
  · intro x
    have dec : (P.eval x:ℝ) = (∑ i : R, (t i).term x) +
        ((2:ℝ)^(-((L*w:ℕ):ℤ)) * y x + (2:ℝ)^((H*w:ℕ):ℤ) * z x) :=
      (recov x).2.2
    rw [dec, ey, ez, Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl

end Patch

open Patch

/-- The accuracy needed at a single window [−Lw,Hw]. -/
public def Patch.required (K H : ℕ) :=
  Polygon.request (4*K) K H (Polygon.depthBound (4*K))

/-- Width sufficient to reach one prescribed length and pay for rounding. -/
public def Patch.minWidth (K step start : ℕ) :=
  let N := 4*K
  let D := branchDenom N
  max ((start+1)*((N*N+2)*(D*step)))
    (max (powerCap (2*D*(K+Polygon.depthBound N)) (2*N)*D)
      (startExp (2*(12000*K+3)) 2 1))

public theorem Patch.Ready.expand {K L H w step start : ℕ} (hp : 0 < step)
    (ge : minWidth K step start ≤ w)
    (cross : let a := Polygon.blocksAt (4*K) step w
             start ≤ a → Layer (branchDenom (4*K)) (required K H) (branchDenom (4*K)*step*a))
    (hl : 2*(12000*K+3) < L) (lh : L ≤ H) :
    CanExpand K L H w := by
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
  have straighten := Polygon.straighten N K H w step hp (cross k0) low trees
  have grow := exp_bound (2*M) 2 1 (by decide) b2
  change 2*M < L at hl
  intro V _ hK G r hr s hs leg hinj _
  have hsK := leg_bound hK hinj
  have hm : 12000*K*w+w+2 ≤ M*w := by
    unfold M
    rw [add_mul]
    omega
  obtain ⟨P,hp,pe⟩ := initial hK G r hr leg hinj
  have gap : M*w+1 < L*w+H*w := by
    have a := Nat.mul_lt_mul_of_pos_right hl hw
    have b := Nat.mul_lt_mul_of_pos_right (hl.trans_le lh) hw
    rw [mul_assoc] at a b
    omega
  obtain ⟨J,_,u,hc,hu,eq⟩ := (straighten s hs hsK P hp).exact_expansion hl lh hp hs hsK hm gap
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
      apply if_neg
      intro h
      apply hx
      intro i
      rw [← h.leg i]
      exact ⟨(hr _).fst _ _, (hr _).snd _ _⟩
    rw [z,Int.cast_zero]
    exact (Finset.sum_eq_zero fun i _ => by rw [(hu (σ i)).2 x hx,Int.cast_zero,mul_zero]).symm

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
