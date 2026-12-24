module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Uniform

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Classical Pointwise
variable {K S S' I X : Type} [Field K]

variable {A B : Alpha K S} {U V : Set (Obj K S)} {l : ℕ} {x : Obj K S}

lemma Ready.extend (hl : 0 < l) (p : A ⊆ Ready (V^l)) : pad l A ⊆ Ready V := by
  rintro _ ⟨⟨n,y⟩,mem,rfl⟩
  obtain ⟨hn,r,s,hr,h⟩ := p mem
  change r.obj ∈ (V^l)^n at hr
  rw [← pow_mul] at hr
  exact ⟨Nat.mul_pos hl hn,r,s,hr,h⟩

private def share (η : ℝ) (d : ℕ) := (η/2) / (1+d)

private lemma share_pos {η : ℝ} (h : 0 < η) (d : ℕ) : 0 < share η d := by
  unfold share; positivity

private lemma shared {η H : ℝ} (h : 0 < η) (hH : 0 ≤ H)
    {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) (d : ℕ) :
    share η d * (H+d*j+i) ≤ η/2 * (H+n) := by
  unfold share
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
  rw [mul_assoc (η/2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) d]

/-- Each type, regardless of its multiplicity, pays its fixed fee only once. -/
theorem aggregate (fb : B.Finite) (pos : ∀ p ∈ B, 0 < p.1)
    (ok : ∀ l y, (l,y) ∈ B → CertifiedSpan y (V^l)) (η : ℝ) (hη : 0 < η) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ Ready V ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ H : ℝ, 0 ≤ H → ∀ y ∈ Words B n,
        DualBound (Words D n) H (η*(H+n)+C) y := by
  induction B,fb using Set.Finite.induction_on generalizing η with
  | empty =>
    refine ⟨∅,Set.finite_empty,Set.empty_subset _,0,le_rfl,?_⟩
    intro n H hH y hy
    exact (DualBound.refl hy H).mono Set.Subset.rfl le_rfl (by positivity)
  | @insert p B _ fb ih =>
    obtain ⟨l,y⟩ := p
    have hl : 0 < l := pos _ (Set.mem_insert _ _)
    obtain ⟨aB,LB⟩ := words_light fb
    obtain ⟨A,fa,sub,c,hc,left⟩ := ok l y (Set.mem_insert _ _) _ (share_pos hη aB)
    let D := pad l A
    have fd : D.Finite := fa.image _
    obtain ⟨aD,LD⟩ := words_light fd
    obtain ⟨E,fe,valid,d,hd,right⟩ :=
      ih (fun v hv => pos v (Set.mem_insert_of_mem _ hv))
        (fun j z hz => ok j z (Set.mem_insert_of_mem _ hz)) _ (share_pos hη aD)
    refine ⟨D ∪ E,fd.union fe,Set.union_subset (Ready.extend hl sub) valid,c+d,
      add_nonneg hc hd,?_⟩
    intro n H hH v hv
    obtain ⟨k,j,ij,z,hz,rfl⟩ := word_insert hv
    have b : l*k ≤ n := by omega
    have a : k ≤ n := (Nat.le_mul_of_pos_left k hl).trans b
    have g : j ≤ n := by omega
    have hL := (left k (H+aB*j) (by positivity)).mono (words_pad hl) le_rfl
      (add_le_add_left (shared hη hH a g aB) c)
    have hR := (right j (H+aD*(l*k:ℕ)) (by positivity) z hz).mono
      Set.Subset.rfl le_rfl (add_le_add_left (shared hη hH g b aD) d)
    apply (hL.mul hR (LB _ z hz) (LD _)).mono _ le_rfl
    · exact le_of_eq (by ring)
    rintro _ ⟨_,hu,_,hw,rfl⟩
    rw [← ij]
    exact word_mul (words_mono Set.subset_union_left hu) (words_mono Set.subset_union_right hw)

/-- Substitute a comparison in all of its local restrictions, with an
additive fixed cost independent of length and test height. -/
theorem CertifiedSpan.substitute (h : CertifiedSpan x U)
    (change : ∀ l y, (l,y) ∈ Packets U → 0 < l → CertifiedSpan y (V^l)) :
    CertifiedSpan x V := by
  intro η hη
  have hs : 0 < η/2 := by positivity
  obtain ⟨A,fa,sub,c,hc,outer⟩ := h _ hs
  obtain ⟨D,fd,valid,d,hd,inner⟩ := aggregate fa (fun _ h => (sub h).1)
    (fun l y h => change l y (Ready.packets (sub h)) (sub h).1) _ hs
  refine ⟨D,fd,valid,c+d,add_nonneg hc hd,?_⟩
  intro n H hH
  exact ((outer n H hH).trans (inner n H hH)).mono Set.Subset.rfl le_rfl (le_of_eq (by ring))

/-- The first list is given at arbitrarily late multiples of one block.
Substitution costs at most the other half of the bit allowance. -/
theorem BlockTests.combine {c e b τ : ℕ} {x : Obj K S}
    (he : 0 < e) (hb : 0 < b) (fin : B.Finite)
    (sold : ∀ l y, (l,y) ∈ B → 0 < l → CertifiedSpan y (V^l))
    (hit : ∀ k ≥ τ, DualBound (Words B (b*k)) ((c:ℝ)*(b*k:ℕ))
      (1/((2*e:ℕ):ℝ)*(b*k:ℕ)) (x^(b*k))) :
    BlockTests x V c e := by
  let B' := B ∩ {p | 0 < p.1}
  let δ := 1/(4*(e:ℝ)*(c+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨D,fd,sub,C,_,inner⟩ :=
    aggregate (B:=B') (fin.inter_of_left _) (fun _ g => g.2)
      (fun i z h => sold i z h.1 h.2) δ hd
  obtain ⟨N,hN⟩ := exists_nat_gt (4*(e:ℝ)*C)
  refine ⟨D,fd,sub,b,hb,max τ N,?_⟩
  intro k hk
  obtain ⟨go,hk'⟩ := max_le_iff.mp hk
  have larg : 4*(e:ℝ)*C < (↑(b*k:ℕ):ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (hk'.trans (Nat.le_mul_of_pos_left _ hb)))
  have keep : Words B (b*k) ⊆ Words B' (b*k) := by
    rintro _ ⟨I,fi,l,w,hl,hw,len,rfl⟩
    exact ⟨I,fi,l,w,hl,fun i => ⟨hw i,hl i⟩,len,rfl⟩
  apply (((hit k go).mono keep le_rfl le_rfl).trans
    (inner (b*k) _ (by positivity))).mono Set.Subset.rfl le_rfl
  have eq (m : ℝ) : δ*(c*m+m)=m/(4*(e:ℝ)) := by unfold δ;field_simp
  rw [eq,Nat.cast_mul (m:=2),Nat.cast_ofNat]
  field_simp
  linarith

lemma BlockTests.of_single [Finite S] {c e b : ℕ} {x : Obj K S} {p : ℝ}
    (he : 0 < e) (hb : 0 < b) (h : Single (Packets V) b (x^b) p)
    (fee : p ≤ 1/((2*e:ℕ):ℝ)*b) : BlockTests x V c e := by
  obtain ⟨A,fa,sub,test⟩ := h
  apply BlockTests.combine (τ:=0) he hb fa (fun _ _ h _ => CertifiedSpan.res (sub h))
  intro k _
  rw [pow_mul,Nat.cast_mul,←mul_assoc (1/((2*e:ℕ):ℝ))]
  exact ((test.powers k).test _).mono Set.Subset.rfl le_rfl
    (mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg _))


end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
