module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Mask

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Classical Pointwise
variable {K S S' I X : Type} [Field K]

def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

lemma words_pad {A : Alpha K S} {m k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

lemma AtOne.mul {A : Alpha K S} {x y : Obj K S} {m n : ℕ} {p q : ℝ}
    (h : AtOne A m x p) (g : AtOne A n y q) :
    AtOne A (m+n) (x*y) (p+q) := by
  obtain ⟨s,I,_,w,d,rfl,hi,he,hf⟩ := h
  obtain ⟨v,J,_,z,e,rfl,hj,hg,hk⟩ := g
  refine ⟨s.prod v,I × J,inferInstance,fun l => tmul (w l.1) (z l.2),
    fun l => d l.1 * e l.2,Raw.prod_obj ..,?_,?_,fun l => word_mul (hf l.1) (hk l.2)⟩
  · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul hi hj (Nat.cast_nonneg _) (by positivity)
  · rintro ⟨u,t⟩
    change s.val u * v.val t = _
    rw [he,hg,Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

lemma AtOne.powers {A : Alpha K S} {x : Obj K S} {m : ℕ} {p : ℝ}
    (h : AtOne A m x p) :
    ∀ n : ℕ, AtOne A (m*n) (x^n) (p*n) := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact AtOne.member word_one
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h

/-- A nonzero entry of a live supply gives the same multiple of every
coordinate vector. It cancels from the zero test on each slice. -/
def UnitRows (A : Alpha K S) (x : Obj K S) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ ∃ a : K, a ≠ 0 ∧
    ∀ i : r.X, (1,(Raw.of r.lay (fun j => if j = i then a else 0)).obj) ∈ A

lemma UnitRows.append {A : Alpha K S} {n : ℕ} {x z : Obj K S} {c p : ℝ}
    (b : UnitRows A x) (h : DualBound (Words A n) c p z) :
    DualBound (Words A (n+1)) c (p+coinBits x) (z*x) := by
  obtain ⟨s,rfl,a,ha,units⟩ := b
  by_cases hz : s.obj = 0
  · rw [hz,mul_zero]
    exact DualBound.zero _ _ _
  obtain ⟨r,rfl⟩ := z.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hw,H⟩ := h.tests r rfl
  let e (i j : s.X) := if j = i then a else 0
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ (Finset.univ : Finset s.X))
    (fun w => tmul w.1 (e w.2)) ?_ ?_ ?_)
  · rw [Finset.card_product,Finset.card_univ,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    have size := (card_le_rpow_bits s.X).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (bits_le_coins s hz))
    exact mul_le_mul hu size (by positivity) (by positivity)
  · rintro ⟨u,i⟩ d
    exact word_mul (hw u (Finset.mem_product.mp d).1) (word_single (units i) one_pos)
  intro f hf cancel
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have vanish := H (fun i => f (i,j)) (fun i => hf (i,j)) (by
    intro u he
    have at_j := cancel (u,j) (Finset.mem_product.mpr ⟨he,Finset.mem_univ j⟩)
    apply (mul_eq_zero.mp (show (∑ i, f (i,j) * u i) * a = 0 from ?_)).resolve_right ha
    simpa [Fintype.sum_prod_type,tmul,e,Finset.sum_mul,mul_assoc] using at_j)
  simpa only [tmul,Finset.sum_mul,mul_assoc,zero_mul] using congrArg (· * s.val j) vanish

lemma UnitRows.powers {A : Alpha K S} {n : ℕ} {x z : Obj K S} {c p : ℝ}
    (b : UnitRows A x) (h : DualBound (Words A n) c p z) (i : ℕ) :
    DualBound (Words A (n+i)) c (p+coinBits x*(i:ℝ)) (z*x^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one,← add_assoc,← add_assoc,← mul_assoc]
    exact b.append ih

variable {V : Set (Obj K S)} {x : Obj K S} {n : ℕ} {A : Alpha K S}

lemma Ready.units (live : Live V) (x : Obj K S) :
    ∃ B : Alpha K S, B.Finite ∧ B ⊆ Ready V ∧ UnitRows B x := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨y,hy,hne⟩ := live
  obtain ⟨r,rfl⟩ := y.exists_rep
  obtain ⟨j,hj⟩ := Raw.exists_ne hne
  let _ := Fintype.ofFinite r.X
  let f (i z : s.X) := if z = i then r.val j else 0
  let p (i : s.X) := (1,(Raw.of s.lay (f i)).obj)
  refine ⟨Set.range p,Set.finite_range _,?_,s,rfl,r.val j,hj,fun i => ⟨i,rfl⟩⟩
  rintro _ ⟨i,rfl⟩
  let l := r.lay.prod s.lay
  refine ⟨one_pos,r,Raw.of s.lay (f i),by change r.obj ∈ V^1; rwa [pow_one],rfl,
    fun z => if z=(j,i) then 1 else 0,?_,fun z => by dsimp only; split <;> simp,?_⟩
  · exact Layout.pure_eq (L:=l) (M:=l) (f:=id) (g:=fun _ => (j,i))
      l.local_id fun t _ _ _ => l.refl t _
  · intro z
    change f i z = ∑ᶠ a, r.val a * ((if (a,z) = (j,i) then 1 else 0 : ℤ):K)
    rw [finsum_eq_sum_of_fintype,sum_eq_single j]
    · by_cases h : z=i <;> simp [f,h]
    · intro a _ ha; simp [ha]
    · simp

lemma Ready.merge (sub : A ⊆ Ready V) : Words A n ⊆ images V n := by
  intro y hy
  refine word_induction hy ?_ ?_ ?_
  · exact ⟨Raw.one K S,Raw.one K S,by simp,rfl,fun _ => 1,Layout.pure_const _ _,
      fun _ => Or.inr rfl,fun j => by
        change 1 = ∑ᶠ _ : Unit, (1:K)*(↑(1:ℤ))
        simp [finsum_eq_sum_of_fintype]⟩
  · exact fun _ _ _ h => (sub h).2
  · rintro _ _ _ _ ⟨r,s,hr,rfl,f⟩ ⟨t,u,ht,rfl,g⟩
    exact ⟨r.prod t,s.prod u,by rw [Raw.prod_obj,pow_add]; exact Set.mul_mem_mul hr ht,
      rfl,f.tensor g⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
