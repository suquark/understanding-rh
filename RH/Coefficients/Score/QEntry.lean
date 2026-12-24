module
public import RH.Coefficients.Score.QGrid
public import RH.Coefficients.Score.QShift

/-! A local identity of polynomials gives an identity of entries even
when every other corrected factor and all original taps are present. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
open Graded PowerProjection Finset
open scoped Classical
variable {R L X Y : Type} [CommRing R] [Fintype Y]
    (T : Bose R L X) (z : Y → Signal R L X) {p : ℕ}
    {b c : Y → Signal R L X × Signal R L X} (i : Y) (j : T.I)
    (l : L) (d : Deg (X ⊕ Y) (T.I ⊕ Y))

lemma entry_support (h : entry T z p b l d ≠ 0) : d.1 (.inr i) ≤ d.2 (.inr i) := by
  by_contra no
  apply h
  unfold entry
  rw [prod_eq_zero (mem_univ i) (by rw [J,ite_eq_right no]),mul_zero,map_zero]

private lemma expand
    (req : ℕ → Deg (X ⊕ Y) (T.I ⊕ Y)) (m : ℕ → R)
    (old : ∀ q, (Graded.split (req q)).1 =
      ((Graded.split d).1.1,(Graded.split d).1.2 + Finsupp.single j q))
    (rest : ∀ q k, k ≠ i → (req q).1 (.inr k) = d.1 (.inr k) ∧
      (req q).2 (.inr k) = d.2 (.inr k))
    (others : ∀ k, k ≠ i → c k = b k)
    (factor : J p (d.2 (.inr i)) (d.1 (.inr i)) (z i l) ((c i).1 l,(c i).2 l) =
      ∑ q ∈ range (d.2 (.inr i)/p+1),
        MvPolynomial.C (m q) * T.tap j l ^ q *
          J p ((req q).2 (.inr i)) ((req q).1 (.inr i)) (z i l) ((b i).1 l,(b i).2 l)) :
    entry T z p c l d =
      ∑ q ∈ range (d.2 (.inr i)/p+1), entry T z p b l (req q) * m q := by
  unfold entry
  rw [← mul_prod_erase _ _ (mem_univ i),factor,sum_mul,mul_sum,map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [old q,T.powers_add,T.powers_single,Pi.mul_apply,Pi.pow_apply,
    ← mul_prod_erase _ (fun k => J p ((req q).2 (.inr k)) ((req q).1 (.inr k)) (z k l) ((b k).1 l,(b k).2 l))
      (mem_univ i)]
  have same :
      (∏ k ∈ univ.erase i, J p (d.2 (.inr k)) (d.1 (.inr k)) (z k l) ((c k).1 l,(c k).2 l)) =
      ∏ k ∈ univ.erase i, J p ((req q).2 (.inr k)) ((req q).1 (.inr k)) (z k l) ((b k).1 l,(b k).2 l) := by
    refine prod_congr rfl fun k hk => ?_
    have ne := (mem_erase.mp hk).1
    rw [others k ne,(rest q k ne).1,(rest q k ne).2]
  rw [same,MvPolynomial.lcoeff_apply,MvPolynomial.lcoeff_apply,mul_comm _ (m q),
    ← MvPolynomial.coeff_C_mul]
  congr 1
  ac_rfl

variable (hp : 0 < p) (v : ℕ → ℤ)
    (here : ∀ u : L, PowerProjection.move p
      ((b i).1 u,(b i).2 u) ((c i).1 u,(c i).2 u) (T.tap j u) v (z i u))
    (others : ∀ k, k ≠ i → c k = b k)

include hp here others in
lemma power_entry :
    entry T z p c l d = ∑ q ∈ range (d.2 (.inr i)/p + 1),
      entry T z p b l (powerReq (.inr i) (.inl j) p d q) *
        ((PowerProjection.coeff p v (d.2 (.inr i)) q:R)) := by
  refine expand T z i j l d (powerReq (.inr i) (.inl j) p d)
    (fun q => (PowerProjection.coeff p v (d.2 (.inr i)) q:R)) ?_ ?_ others ?_
  · intro q
    apply Prod.ext
    · rfl
    ext k
    change (powerReq (.inr i) (.inl j) p d q).2 (.inl k) =
      d.2 (.inl k) + Finsupp.single j q k
    simp [powerReq,Finsupp.single_apply]
  · intro q k ne
    simp [powerReq,ne.symm]
  · rw [power_eq hp _ _ (here l)]
    refine sum_congr rfl fun q _ => ?_
    simp only [powerReq,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show Sum.inr i ≠ (.inl j : T.I ⊕ Y) by simp),
      add_zero,map_intCast]

include hp here others in
lemma row_entry :
    entry T z p c l d = ∑ q ∈ range (d.2 (.inr i)/p + 1),
      entry T z p b l (rowReq (.inr i) (.inl j) p d q) *
        ((PowerProjection.rowcoeff p v (d.1 (.inr i)) q:R)) := by
  refine expand T z i j l d (rowReq (.inr i) (.inl j) p d)
    (fun q => (PowerProjection.rowcoeff p v (d.1 (.inr i)) q:R)) ?_ ?_ others ?_
  · intro q
    apply Prod.ext
    · ext x
      change (rowReq (.inr i) (.inl j) p d q).1 (.inl x) = d.1 (.inl x)
      simp [rowReq]
    ext k
    change (rowReq (.inr i) (.inl j) p d q).2 (.inl k) =
      d.2 (.inl k) + Finsupp.single j q k
    simp [rowReq,Finsupp.single_apply]
  · intro q k ne
    simp [rowReq,ne.symm]
  · rw [row_eq hp _ _ (here l)]
    refine sum_congr rfl fun q _ => ?_
    simp only [rowReq,Finsupp.add_apply,Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show Sum.inr i ≠ (.inl j : T.I ⊕ Y) by simp),
      add_zero,map_intCast]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Score.Box
end
