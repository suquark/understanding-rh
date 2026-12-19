module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.FiniteStock

/-!
# Finite certificates for powers of one block

A certificate compares powers using finite alphabets. When changing one
letter, leave all other factors unchanged. Only the copies of this
letter need either a fixed linear expansion or a power certificate.
-/
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- These are the only rules that increase the first admissible index.
They use integer data from this step and the indices of its premises. -/
def letterStart (M J u v : ℕ) := max u (M*(J*max v M))
def issueStart (J d q k u : ℕ) := max u ((d + Nat.clog 2 q)*k/J + 1)

noncomputable section

open Tensor TensorHeight
open scoped Classical Pointwise

variable {K S S' : Type} [Field K]

def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A

lemma words_pad {A : Alpha K S} {m k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

lemma AtOne.mul {A : Alpha K S} {x y : Obj K S} {m n : ℕ} {p q : ℝ}
    (h : AtOne A m x p) (g : AtOne A n y q) :
    AtOne A (m+n) (x*y) (p+q) := by
  exact LinearRows.times h g (fun s t hs ht => by rw [Raw.prod_obj]; exact word_mul hs ht)
    (by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)])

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

/-- Each coordinate vector is available at length m. Its coefficient
may be chosen after a short dual test has been applied to that slice. -/
def UnitRows (A : Alpha K S) (m : ℕ) (x : Obj K S) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧
    ∀ i : r.X, (m,(Raw.of r.lay (fun j => if j = i then (1:K) else 0)).obj) ∈ A

lemma UnitRows.append {A : Alpha K S} {m n : ℕ} {x z : Obj K S} {c p : ℝ}
    (b : UnitRows A m x) (hm : 0 < m) (h : DualBound (Words A n) c p z) :
    DualBound (Words A (n+m)) c (p+coinBits x) (z*x) := by
  obtain ⟨s,rfl,units⟩ := b
  by_cases hz : s.obj = 0
  · rw [hz,mul_zero]
    exact DualBound.zero _ _ _
  obtain ⟨r,rfl⟩ := z.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hw,H⟩ := h.tests r rfl
  let e (i j : s.X) := if j = i then (1:K) else 0
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ (Finset.univ : Finset s.X))
    (fun w => tmul w.1 (e w.2)) ?_ ?_ ?_)
  · rw [Finset.card_product,Finset.card_univ,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    have size := (card_le_rpow_bits s.X).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (bits_le_coins s hz))
    exact mul_le_mul hu size (by positivity) (by positivity)
  · rintro ⟨u,i⟩ d
    exact word_mul (hw u (Finset.mem_product.mp d).1) (word_single (units i) hm)
  intro f hf cancel
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have vanish := H (fun i => f (i,j)) (fun i => hf (i,j)) (by
    intro u he
    have at_j := cancel (u,j) (Finset.mem_product.mpr ⟨he,Finset.mem_univ j⟩)
    simpa [Fintype.sum_prod_type,tmul,e] using at_j)
  simpa only [tmul,Finset.sum_mul,mul_assoc,zero_mul] using congrArg (· * s.val j) vanish

lemma UnitRows.powers {A : Alpha K S} {m n : ℕ} {x z : Obj K S} {c p : ℝ}
    (b : UnitRows A m x) (hm : 0 < m) (h : DualBound (Words A n) c p z) (i : ℕ) :
    DualBound (Words A (n+m*i)) c (p+coinBits x*(i:ℝ)) (z*x^i) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one,← add_assoc,← add_assoc,← mul_assoc]
    exact b.append hm ih

/-- Use individual coordinates while they fit the allowance.
Otherwise take all complete blocks and expand just the remainder. -/
def splitCopies (M J L k : ℕ) : ℕ × ℕ :=
  if M*k ≤ L then (0,k) else (k/J,k%J)

theorem partitionCopies {M J σ L : ℕ} (hj : 0 < J)
    (large : M*(J*max σ M) ≤ L) (k : ℕ) :
    let (n,i) := splitCopies M J L k
    k = J*n+i ∧ M*i ≤ L ∧ (n = 0 ∨ σ ≤ n ∧ L ≤ (M+1)*(J*n)) := by
  by_cases h : M*k ≤ L
  · rw [splitCopies,ite_eq_left h]
    exact ⟨by simp,h,Or.inl rfl⟩
  · rw [splitCopies,ite_eq_right h]
    have big := Nat.lt_of_le_of_lt large (Nat.lt_of_not_le h)
    have many : max σ M ≤ k/J :=
      (Nat.le_div_iff_mul_le hj).mpr (by
        rw [Nat.mul_comm]
        exact (Nat.lt_of_mul_lt_mul_left big).le)
    have hm : 0 < M := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    have r := (Nat.mod_lt k hj).le
    have cheap : M*(k%J) ≤ L := by
      apply le_trans _ large
      exact Nat.mul_le_mul_left _ (r.trans (Nat.le_mul_of_pos_right _
        (hm.trans_le (le_max_right ..))))
    refine ⟨(Nat.div_add_mod k J).symm,cheap,Or.inr ⟨(le_max_left ..).trans many,?_⟩⟩
    have slack : M*(k%J) ≤ J*(k/J) := by
      rw [mul_comm M]
      exact Nat.mul_le_mul r ((le_max_right ..).trans many)
    calc
      L ≤ M*k := (Nat.lt_of_not_le h).le
      _ = M*(J*(k/J))+M*(k%J) := by rw [← mul_add,Nat.div_add_mod]
      _ ≤ (M+1)*(J*(k/J)) := by rw [add_mul,one_mul]; exact Nat.add_le_add_left slack _

mutual
/-- A direct leaf records just one power. The height rule uses the finite
bill of the supply. No rule assumes an unspecified eventual bound. -/
inductive Runs {K : Type} [Field K] :
    ∀ {S : Type}, Alpha K S → ℕ → Obj K S → ℝ → ℝ → ℕ → Prop where
  | direct {S : Type} {A : Alpha K S} {m : ℕ} {x : Obj K S} {c b p : ℝ}
      (fin : A.Finite) (test : AtOne A m x p) (cheap : p ≤ b*m) :
      Runs A m x c b 0
  | weaken {l₁ : ℕ} {S : Type} {A : Alpha K S} {m : ℕ} {x : Obj K S} {c b u v : ℝ}
      (h : Runs A m x c b l₁) (height : u ≤ c) (cost : b ≤ v) :
      Runs A m x u v l₁
  | trim {l₁ : ℕ} {S : Type} {A : Alpha K S} {m : ℕ} {x : Obj K S} {c b : ℝ}
      (h : Runs A m x c b l₁) :
      Runs (A ∩ {p | 0 < p.1}) m x c b l₁
  | dilate {l₁ : ℕ} {S : Type} {A : Alpha K S} {m k : ℕ} {x : Obj K S} {c b : ℝ}
      (hk : 0 < k) (h : Runs A m x (c*k) (b*k) l₁) :
      Runs (pad k A) (k*m) x c b l₁
  | pull {l₁ : ℕ} {S T : Type} [Finite T] {A : Alpha K T} {m : ℕ} {x : Obj K S} {c b : ℝ}
      {i : S → T} {g : T → S} (hi : Function.LeftInverse g i)
      (h : Runs A m (Obj.map i x) c b l₁) : Runs (A.pre i) m x c b l₁
  /-- Replace each letter by complete blocks and individual coordinates.
  The latter share one allowance, including letters occurring only rarely. -/
  | replace {τ σ : ℕ} {S : Type} {B D : Alpha K S} {m : ℕ}
      {x : Obj K S} {c b d u : ℝ}
      (hm : 0 < m) (outer : Runs B m x c b τ)
      (all : Splice B D c d u σ) :
      Runs D m x c (b+(d+u)) (max τ σ)
  | issue {l₁ : ℕ} [NumberField K] [Rows K] {S : Type} {Z : Alpha K S}
      {fin : Z.Finite} {k d J : ℕ} {D : LocalIndex K → Finset (GradedTensor K S)}
      {a c ε : ℝ} (bill : finiteBill fin D a (1/(k:ℝ)) d)
      (zero : ∀ t, ∀ z ∈ D t, Multiplicative.toAdd z.1.1 = 0 → z.1.2 = 1)
      (x : Raw K S) (hc : 0 < c) (hk : 0 < k) (he : 8 ≤ ε*k) (hj : 0 < J)
      (room : a + ε/2 + c + 2 * bits x.X ≤ 0)
      (incoming : Runs Z J (x.obj^J) c (ε/2) l₁) :
      Runs (available D) J (x.obj^J) c ε (issueStart J d (Fintype.card (LocalIndex K)) k l₁)

  /-- A fixed expansion of each positive-length letter preserves the delay.
  The cost is proportional to its length, with no loss on short words. -/
  | plug {τ : ℕ} {S : Type} {D B : Alpha K S} {x : Obj K S} {m : ℕ} {c b u : ℝ}
      (h : Runs B m x c b τ) (fin : D.Finite)
      (fixed : ∀ i y, (i,y) ∈ B → 0 < i → AtOne D i y (u*i)) :
      Runs D m x c (b+u) τ

/-- For each original letter, record a short and a long expansion
before seeing the exponent. For a word of length j inside a test of
length L, their combined cost will be at most d*j + u*L. -/
inductive Splice {K : Type} [Field K] :
    ∀ {S : Type}, Alpha K S → Alpha K S → ℝ → ℝ → ℝ → ℕ → Prop where
  | nil {S : Type} {c d : ℝ} : Splice (∅ : Alpha K S) ∅ c d 0 0
  | step {τ σ : ℕ} {S : Type} {B D E : Alpha K S} {l M J : ℕ}
      {y : Obj K S} {c d u δ : ℝ}
      (hc : 0 < c) (hd : 0 ≤ d) (hδ : 0 < δ)
      (hl : 0 < l) (hJ : 0 < J)
      (fee : (coinBits y:ℝ) ≤ δ*M) (fb : B.Finite) (fd : D.Finite)
      (short : UnitRows D l y)
      (long : Runs D (l*J) (y^J) ((c+wordLimit fb)*(M+1:ℕ)) d σ)
      (tail : Splice B E (c+wordLimit fd) d u τ) :
      Splice ({(l,y)} ∪ B) (D ∪ E) c d (δ+u) (letterStart M J τ σ)
end

/-- The support is obtained from the finite tables at the leaves.
In particular the support of a composed comparison needs no extra witness. -/
lemma Runs.finite {A : Alpha K S} {m : ℕ} {x : Obj K S} {c b : ℝ} {τ : ℕ}
    (proof : Runs A m x c b τ) : A.Finite := by
  induction proof using Runs.rec
      (motive_2:=fun {_} _ D _ _ _ _ _ => D.Finite) with
  | direct f _ _ => exact f
  | weaken _ _ _ ih => exact ih
  | trim _ ih => exact ih.inter_of_left _
  | dilate _ _ ih => exact ih.image _
  | pull hi _ ih => exact Alpha.finite_pre ih hi
  | replace _ _ _ _ f => exact f
  | nil => exact Set.finite_empty
  | step _ _ _ _ _ _ _ fd _ _ _ _ f => exact fd.union f
  | @issue _ _ _ _ _ _ _ _ _ D =>
    refine Set.finite_iUnion fun t => ?_
    have fs : (blocks (D t)).Finite := Blocks.library_finite ..
    exact fs.image _
  | plug _ f _ _ => exact f

/-- Every successful derivation certifies the indicated delay, with no
unspecified sufficiently large length. -/
theorem Runs.sound {A : Alpha K S} {m : ℕ} {x : Obj K S} {c b : ℝ} {τ : ℕ}
    (proof : Runs A m x c b τ) :
    ∀ n : ℕ, τ ≤ n → DualBound (Words A (m*n)) (c * (m*n : ℕ)) (b * (m*n : ℕ)) (x^n) := by
  induction proof using Runs.rec
      (motive_2:=fun {_} B D c d u τ _ =>
        ∀ (L : ℕ), τ ≤ L → ∀ (j : ℕ), j ≤ L → ∀ y ∈ Words B j,
          DualBound (Words D j) (c*L) (d*j+u*L) y) with
  | direct fin test cheap =>
    intro n _
    refine ((test.powers n).test _).mono Set.Subset.rfl le_rfl ?_
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg n)
  | weaken _ height cost ih =>
    exact fun n hn => (ih n hn).mono Set.Subset.rfl (by gcongr) (by gcongr)
  | trim _ ih =>
    refine fun n hn => (ih n hn).mono ?_ le_rfl le_rfl
    rintro _ ⟨I,fi,l,w,hl,hw,len,rfl⟩
    exact ⟨I,fi,l,w,hl,fun i => ⟨hw i,hl i⟩,len,rfl⟩
  | @dilate _ S A m k x c b hk _ ih =>
    intro n hn
    have t := ih n hn
    rw [Nat.mul_assoc]
    refine t.mono (words_pad hk) ?_ ?_
    · rw [Nat.cast_mul k, mul_assoc]
    · rw [Nat.cast_mul k, mul_assoc]
  | pull hi _ ih =>
    intro n hn
    have t := ih n hn
    rw [← map_pow] at t
    exact t.word_unmap hi
  | @replace τ σ S B D m x c b d u hm _ _ outer all =>
    intro n hn
    obtain ⟨ht,hs⟩ := max_le_iff.mp hn
    rw [add_mul, add_mul]
    exact (outer n ht).trans
      (all _ (hs.trans (Nat.le_mul_of_pos_left _ hm)) _ le_rfl)
  | nil L _ j _ y hy =>
    have eq : j = 0 := by
      by_contra! h
      rw [words_empty (Nat.pos_of_ne_zero h)] at hy
      exact hy
    subst j
    rw [Nat.cast_zero,mul_zero,zero_mul,zero_add]
    exact DualBound.refl hy _
  | @step τ σ S B D E l M J y c d u δ hc hd hδ hl hJ fee fb fd short _ _ long tail L hL n hn v hv =>
    let a : ℝ := wordLimit fb
    have ha : 0 ≤ a := Nat.cast_nonneg _
    obtain ⟨ht,hs⟩ := max_le_iff.mp hL
    obtain ⟨i,j,ij,t,hu,z,hz,rfl⟩ := word_union hv
    obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hu
    have bound : l*k ≤ L := by omega
    have used : DualBound (Words D (l*k)) ((c+a)*L) (d*(l*k : ℕ)+δ*L) (y^k) := by
      have cut := partitionCopies hJ hs k
      obtain ⟨r,i,eq⟩ : ∃ r i, splitCopies M J L k = (r,i) := ⟨_,_,rfl⟩
      rw [eq] at cut
      obtain ⟨ek,cheap,choice⟩ := cut
      have bulk : DualBound (Words D (l*(J*r))) ((c+a)*L)
          (d*(l*(J*r) : ℕ)) (y^(J*r)) := by
        rcases choice with rfl | ⟨enough,paid⟩
        · simp only [Nat.cast_zero,mul_zero,pow_zero]
          exact DualBound.refl word_one _
        · have take := long r enough
          rw [← pow_mul,Nat.mul_assoc] at take
          refine take.mono Set.Subset.rfl ?_ le_rfl
          rw [mul_assoc,←Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (paid.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hl))))
            (by positivity)
      rw [ek,pow_add,Nat.mul_add]
      refine (short.powers hl bulk i).mono Set.Subset.rfl le_rfl (add_le_add ?_ ?_)
      · gcongr; omega
      · refine (mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg i)).trans ?_
        rw [mul_assoc,← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cheap) hδ.le
    have other := tail L ht j (by omega) z hz
    rw [add_mul] at used other
    have same := (words_light fb _ _ hz).mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show j ≤ L by omega)) ha)
    have small : ∀ w ∈ Words D (l*k), w.Light (↑(wordLimit fd)*L) :=
      fun w h => (words_light fd _ w h).mono
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (Nat.cast_nonneg _))
    refine (used.mul other same small).mono ?_ le_rfl ?_
    · rintro _ ⟨_,hr,_,hw,rfl⟩
      rw [← ij]
      exact word_mul (words_mono Set.subset_union_left hr) (words_mono Set.subset_union_right hw)
    · rw [← ij,Nat.cast_add]
      exact le_of_eq (by ring)
  | @issue τ _ _ S Z fin k d J D a c ε bill zero x hc hk he hj room _ t =>
    simp only [← pow_mul] at t ⊢
    intro n hn
    change max τ ((d + Nat.clog 2 (Fintype.card (LocalIndex K))) * k / J + 1) ≤ n at hn
    obtain ⟨ht,hq⟩ := max_le_iff.mp hn
    exact bill.redeem zero x hc hk he room _
      (le_trans (Nat.lt_mul_div_succ _ hj) (Nat.mul_le_mul_left J hq)) (t n ht)

  | @plug τ S D B x m c b u _ fin fixed ih =>
    intro n hn
    rw [add_mul]
    apply (ih n hn).trans
    intro y hy
    suffices AtOne D (m*n) y (u*(m*n : ℕ)) from this.test _
    refine word_induction hy ?_ (fun i v hi hv => fixed i v hv hi) ?_
    · simp only [Nat.cast_zero,mul_zero]
      exact AtOne.member word_one
    · intro i j v w h k
      simpa only [Nat.cast_add,mul_add] using h.mul k

/-- Take the union of the finitely many tables, once per positive letter. -/
lemma Runs.of_fixed {τ : ℕ} {D B : Alpha K S} {x : Obj K S} {m : ℕ} {c b u : ℝ}
    (h : Runs B m x c b τ)
    (fixed : ∀ i y, (i,y) ∈ B → 0 < i → Single D i y (u*i)) :
    ∃ A : Alpha K S, A ⊆ D ∧ Runs A m x c (b+u) τ := by
  let I := B ∩ {p | 0 < p.1}
  let : Finite I := h.finite.inter_of_left _
  choose A f sub cert using (fun i : I => fixed _ _ i.property.1 i.property.2)
  have F := Set.finite_iUnion f
  refine ⟨⋃ i, A i, Set.iUnion_subset sub, h.plug F ?_⟩
  intro i y hy hi
  obtain ⟨s,J,_,w,d,eq,card,sum,cols⟩ := cert ⟨(i,y),hy,hi⟩
  exact ⟨s,J,inferInstance,w,d,eq,card,sum,fun j =>
    words_mono (Set.subset_iUnion _ _) (cols j)⟩
