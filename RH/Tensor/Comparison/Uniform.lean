module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.BinaryRows

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor TensorHeight Finset
open scoped Classical Pointwise
variable {K S S' I X : Type} [Field K]

/-- Fix a finite list of binary images before the length and the height are
specified. Every test costs at most η times their sum plus one fixed fee. -/
def CertifiedSpan (x : Obj K S) (V : Set (Obj K S)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : Alpha K S, A.Finite ∧ A ⊆ Ready V ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ H : ℝ, 0 ≤ H →
      DualBound (Words A n) H (η*(H+n)+C) (x^n)

/-- To verify the bound it suffices to supply complete blocks at the
requested precision. The omitted suffix has bounded length. -/
def BlockTests (x : Obj K S) (V : Set (Obj K S)) (c e : ℕ) : Prop :=
  ∃ A : Alpha K S, A.Finite ∧ A ⊆ Ready V ∧
    ∃ b > 0, ∃ τ : ℕ, ∀ k ≥ τ, DualBound (Words A (b*k)) ((c:ℝ)*(b*k:ℕ))
      (1/(e:ℝ)*(b*k:ℕ)) (x^(b*k))

variable {x : Obj K S} {U V : Set (Obj K S)} {A : Alpha K S}

private lemma coordinates (u : UnitRows A x) (n : ℕ) (H : ℝ) :
    DualBound (Words A n) H (coinBits x*(n:ℝ)) (x^n) := by
  have base : DualBound (Words A 0) H 0 1 := DualBound.refl word_one _
  simpa using u.powers base n

theorem CertifiedSpan.of_blocks (live : Live V)
    (p : ∀ c e : ℕ, 0 < c → 0 < e → BlockTests x V c e) : CertifiedSpan x V := by
  intro η hη
  obtain ⟨e,he⟩ := exists_nat_gt (1/η)
  have he' : (0:ℝ) < e := lt_trans (by positivity) he
  have hrate : 1/(e:ℝ) ≤ η := by
    rw [div_le_iff₀ he',mul_comm]; exact (div_lt_iff₀ hη).mp he |>.le
  obtain ⟨c,hc⟩ := exists_nat_gt ((coinBits x:ℝ)/η)
  have hd : (coinBits x:ℝ) ≤ η*c := by
    rw [mul_comm]; exact ((div_lt_iff₀ hη).mp hc).le
  have hcp : (0:ℝ)<c := lt_of_le_of_lt (by positivity) hc
  obtain ⟨B,fb,sb,b,hb,τ,blocks⟩ := p c e (Nat.cast_pos.mp hcp) (Nat.cast_pos.mp he')
  obtain ⟨D,fd,sd,unit⟩ := Ready.units live x
  let A := B ∪ D
  have basis : UnitRows A x := by
    obtain ⟨s,hs,a,ha,ok⟩ := unit
    exact ⟨s,hs,a,ha,fun i => Or.inr (ok i)⟩
  let C := (coinBits x:ℝ)*(b*τ:ℕ)
  have hc0 : 0 ≤ C := by unfold C; positivity
  refine ⟨A,fb.union fd,Set.union_subset sb sd,C+coinBits x*b,by positivity,?_⟩
  intro n H hH
  let k := n/b
  have bound : DualBound (Words A (b*k)) H (η*(H+n)+C) (x^(b*k)) := by
    by_cases hk : τ ≤ k
    · by_cases pay : H ≤ (c:ℝ)*(b*k:ℕ)
      · apply (blocks k hk).mono (words_mono Set.subset_union_left) pay
        apply le_add_of_le_of_nonneg _ hc0
        exact mul_le_mul hrate ((Nat.cast_le.mpr (Nat.mul_div_le n b)).trans
          (le_add_of_nonneg_left hH)) (Nat.cast_nonneg _) hη.le
      apply (coordinates basis _ H).mono Set.Subset.rfl le_rfl
      apply le_add_of_le_of_nonneg _ hc0
      apply (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((lt_of_not_ge pay).le.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hη.le
    apply (coordinates basis _ H).mono Set.Subset.rfl le_rfl
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left b (by omega)))
      (Nat.cast_nonneg _)
  have h := basis.powers bound (n%b)
  unfold k at h
  rw [←pow_add,Nat.div_add_mod,add_assoc] at h
  exact h.mono Set.Subset.rfl le_rfl (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mod_lt n hb).le) (Nat.cast_nonneg _)) _) _)

lemma CertifiedSpan.zero (V : Set (Obj K S)) : CertifiedSpan 0 V := by
  intro η hη
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,0,le_rfl,?_⟩
  intro n H hH
  rcases Nat.eq_zero_or_pos n with rfl|h
  · rw [pow_zero]
    exact (DualBound.refl word_one H).mono Set.Subset.rfl le_rfl (by positivity)
  · rw [zero_pow h.ne']
    exact DualBound.zero _ _ _

lemma CertifiedSpan.mono (h : CertifiedSpan x U) (incl : U ⊆ V) : CertifiedSpan x V := by
  intro η hη
  obtain ⟨A,fa,sub,g⟩ := h η hη
  refine ⟨A,fa,?_,g⟩
  intro p hp
  obtain ⟨pos,r,s,hr,m⟩ := sub hp
  exact ⟨pos,r,s,Set.pow_subset_pow_left incl hr,m⟩

lemma CertifiedSpan.res [Finite S] (h : ∃ y ∈ V, y.Res x) : CertifiedSpan x V := by
  by_cases hx : x = 0
  · rw [hx]; exact zero _
  obtain ⟨y,hy,hr⟩ := h
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨s,rfl⟩ := x.exists_rep
  apply of_blocks ⟨r.obj,hy,hr.ne hx⟩
  intro c e _ he
  let d := TensorHeight.maskDegree (r.lay.prod s.lay)
  let n := polyLength 1 d e
  have np : 0 < n := polyLength_pos ..
  have fee : (((n+1)^d:ℕ):ℝ) ≤ 2^(1/(e:ℝ)*n) :=
    by simpa using poly_at 1 (d:=d) (n:=n) he le_rfl
  obtain ⟨A,fa,sub,p⟩ := mask_block r s hr hy np fee
  refine ⟨A,fa,sub,n,np,0,fun k _ => ?_⟩
  rw [Nat.cast_mul,←mul_assoc (1/(e:ℝ)),pow_mul]
  exact (p.powers k).test _

lemma CertifiedSpan.cheap (p : CertifiedSpan x V) (c ε : ℝ) (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Ready V ∧ ∃ N : ℕ, ∀ n ≥ N,
      DualBound (Words A n) (c*n) (ε*n) (x^n) := by
  let η := ε/(2*(c+1))
  obtain ⟨A,ha,sub,C,_,w⟩ := p η (by unfold η; positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/ε)
  refine ⟨A,ha,sub,N,?_⟩
  intro n hn
  refine (w n _ (by positivity : 0 ≤ c*(n:ℝ))).mono Set.Subset.rfl le_rfl ?_
  have h' := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hw : η*(c*n+n) = ε*n/2 := by unfold η; field_simp
  rw [hw]
  linarith


end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
