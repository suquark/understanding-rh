module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Sites

/-!
# Dual bounds for words of tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section ShortEntry

variable {x y : K} {a b : ℝ}

lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x := by
  intro k
  obtain ⟨z,e,hz⟩ := h k
  exact ⟨z,e,hz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩

lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) := by
  intro k
  obtain ⟨m,rfl,u⟩ := h k
  obtain ⟨n,rfl,v⟩ := g k
  refine ⟨m*n,Int.cast_mul ..,?_⟩
  rw [Int.cast_mul,abs_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul u v (abs_nonneg _) (by positivity)

lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨1,Int.cast_one,by simp⟩

lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨0,Int.cast_zero,by rw [Int.cast_zero,abs_zero]; positivity⟩

lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨n,rfl,h⟩

lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  choose z e u using (fun i => h i k)
  refine ⟨∑ i, z i,by rw [Int.cast_sum]; exact Finset.sum_congr rfl fun i _ => e i,?_⟩
  rw [Int.cast_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => u i)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)

namespace FiniteHeight

def integer (D : ℕ) (q : ℚ) : ℤ := ((D/q.den : ℕ):ℤ) * q.num

def billRat (A : Finset ℚ) : ℕ :=
  Nat.clog 2 (A.sup fun q => (integer (A.lcm Rat.den) q).natAbs)

def bill (E : Finset K) : ℕ :=
  if h : Nonempty (ℚ ≃+* K) then billRat (E.image h.some.symm) else 0

lemma bill_rat (e : ℚ ≃+* K) (E : Finset K) : bill E = billRat (E.image e.symm) := by
  have h : Nonempty (ℚ ≃+* K) := ⟨e⟩
  have eq : h.some = e := by ext; simp
  rw [bill,dite_eq_left h,eq]

/-- Both height tests use the same denominator and the same cleared integers. -/
def factor (e : ℚ ≃+* K) (E : Finset K) : K := e ((E.image e.symm).lcm Rat.den : ℕ)
def entry (e : ℚ ≃+* K) (E : Finset K) (x : K) : ℤ :=
  integer ((E.image e.symm).lcm Rat.den) (e.symm x)

lemma clears (e : ℚ ≃+* K) (E : Finset K) :
    factor e E ≠ 0 ∧ ∀ x ∈ E, (entry e E x:K) = factor e E*x := by
  let D := (E.image e.symm).lcm Rat.den
  have nz : D ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _
  refine ⟨(map_ne_zero_iff e e.injective).mpr (by exact_mod_cast nz), fun x hx => ?_⟩
  let q := e.symm x
  have hd : q.den ∣ D := Finset.dvd_lcm (f:=Rat.den) (Finset.mem_image_of_mem _ hx)
  have eq : (integer D q:ℚ) = D*q := by
    rw [integer,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num,← mul_assoc,
      ← Nat.cast_mul,Nat.div_mul_cancel hd]
  change (integer D q:K) = e D*x
  rw [← map_intCast e,eq,map_mul]
  exact congrArg (e D * ·) (e.apply_symm_apply x)

lemma paid (E : Finset K) : ∃ d : K, d ≠ 0 ∧ ∀ x ∈ E, ShortEntry (bill E) (d*x) := by
  by_cases h : Nonempty (ℚ ≃+* K)
  swap
  · exact ⟨1,one_ne_zero,fun _ _ e => (h ⟨e⟩).elim⟩
  obtain ⟨e⟩ := h
  obtain ⟨nz,hx⟩ := clears e E
  refine ⟨factor e E,nz,fun x m _ => ⟨entry e E x,hx x m,?_⟩⟩
  rw [bill_rat e,Real.rpow_natCast,← Int.cast_abs,← Nat.cast_natAbs]
  let A := E.image e.symm
  have cap := Nat.le_pow_clog (by decide : 1 < 2)
    (A.sup fun y => (integer (A.lcm Rat.den) y).natAbs)
  have bound : (entry e E x).natAbs ≤ 2^(billRat A) :=
    (Finset.le_sup (f:=fun y => (integer (A.lcm Rat.den) y).natAbs)
      (Finset.mem_image_of_mem _ m)).trans cap
  exact_mod_cast bound

end FiniteHeight

end ShortEntry

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he

lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩

lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..

lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi

lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi

lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩

lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩

lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)

lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl

lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)

lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl

lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]

end DualBound

/-! ### Alphabet combinatorics -/

section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩

lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩

lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩

lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g

lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩

@[elab_as_elim]
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih

/-- The positive part as generators for the word monoid. -/
def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})

lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g

lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp

lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm

lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩

lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩

lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  refine word_induction h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩

lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩

end

/-! ### Product of tickets -/

section

/-- Our weight bound. For the zero object any weight works. -/
def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)

def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c

variable {x y : Obj K S} {a b c : ℝ}

lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _

lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩

lemma Obj.Light.zero (a : ℝ) : (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩

lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩

lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)

/-- The all-zero tensor represents the same object in all formats. -/
def coinBits : Obj K S → ℕ :=
  Quotient.lift (fun r : Raw K S => if r.obj = 0 then 0 else Nat.clog 2 (Nat.card r.X)) (by
    intro r t h
    have eq : r.obj = t.obj := Raw.obj_eq.mpr h
    rw [eq]
    split
    · rfl
    next hn =>
      rcases Raw.obj_eq.mp eq with ⟨e,_,_⟩|⟨_,z⟩
      · rw [Nat.card_congr e]
      · exact False.elim (hn (Raw.obj_zero.mpr z)))

lemma bits_le_clog (X : Type) : bits X ≤ (Nat.clog 2 (Nat.card X):ℝ) := by
  rw [bits]
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr h),Real.rpow_natCast]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card X)

lemma bits_le_coins (r : Raw K S) (z : r.obj ≠ 0) :
    bits r.X ≤ coinBits r.obj := by
  change bits r.X ≤ ((if r.obj = 0 then 0 else Nat.clog 2 (Nat.card r.X):ℕ):ℝ)
  rw [ite_eq_right z]
  exact bits_le_clog _

/-- The finite set of distinct entries, with every zero table represented by the empty set. -/
def Obj.entrySet : Obj K S → Finset K :=
  Quotient.lift (fun r : Raw K S =>
    if r.obj = 0 then ∅ else (Set.finite_range r.val).toFinset) (by
    intro r t h
    have eq : r.obj = t.obj := Raw.obj_eq.mpr h
    rw [eq]
    split
    · rfl
    next hn =>
      obtain ⟨e,_,v⟩ := Raw.iso_of eq (eq.symm ▸ hn)
      ext x
      simp only [Set.Finite.mem_toFinset, Set.mem_range]
      exact ⟨fun ⟨a,h⟩ => ⟨e a,(v a).symm.trans h⟩,by
        rintro ⟨b,h⟩
        obtain ⟨a,rfl⟩ := e.surjective b
        exact ⟨a,(v a).trans h⟩⟩)

def Obj.capacity (x : Obj K S) : ℕ := coinBits x + FiniteHeight.bill x.entrySet

lemma Obj.shape_cost (r : Raw K S) (z : r.obj ≠ 0) :
    bits r.X ≤ r.obj.capacity :=
  (bits_le_coins r z).trans (Nat.cast_le.mpr (Nat.le_add_right ..))

lemma Obj.light_capacity (x : Obj K S) : x.Light x.capacity := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z]
    exact Obj.Light.zero _
  obtain ⟨d,hd,h⟩ := FiniteHeight.paid r.obj.entrySet
  refine ⟨r,rfl,d,hd,fun i => (h _ ?_).mono ?_⟩
  · change r.val i ∈ if r.obj = 0 then (∅ : Finset K) else (Set.finite_range r.val).toFinset
    rw [ite_eq_right z,Set.Finite.mem_toFinset]
    exact Set.mem_range_self i
  · rw [Obj.capacity,Nat.cast_add]
    linarith [bits_le_coins r z]

private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)

lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq

def wordLimit {A : Alpha K S} (h : A.Finite) : ℕ :=
  h.toFinset.sup fun z => z.2.capacity

lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∀ n, ∀ x ∈ Words A n, x.Light ((wordLimit h:ℝ)*n) := by
  intro n x g
  refine word_induction g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    have hu : x.capacity ≤ wordLimit h :=
      Finset.le_sup (f:=fun p => p.2.capacity) (h.mem_toFinset.mpr hx)
    exact x.light_capacity.mono ((Nat.cast_le.mpr hu).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b

end

/-! ### Exact-cost tickets -/

/-- One layout, one list of columns and one exact linear combination.
The real number N bounds the length of the list. -/
def LinearRows (U : Raw K S → Prop) (x : Obj K S) (N : ℝ) : Prop :=
  ∃ (s : Raw K S) (I : Type) (_ : Fintype I) (w : I → s.X → K) (d : I → K),
    s.obj = x ∧ (Fintype.card I : ℝ) ≤ N ∧
    (∀ i, s.val i = ∑ j, d j * w j i) ∧ ∀ j, U (Raw.of s.lay (w j))

lemma LinearRows.times {U V W : Raw K S → Prop} {a b N : ℝ} {x y : Obj K S}
    (h : LinearRows U x a) (g : LinearRows V y b)
    (prod : ∀ s t, U s → V t → W (s.prod t)) (bound : a*b ≤ N) :
    LinearRows W (x*y) N := by
  obtain ⟨s,I,_,w,d,rfl,hi,he,hf⟩ := h
  obtain ⟨v,J,_,z,e,rfl,hj,hg,hk⟩ := g
  refine ⟨s.prod v,I × J,inferInstance,fun l => tmul (w l.1) (z l.2),
    fun l => d l.1 * e l.2,Raw.prod_obj ..,?_,?_,fun l => prod _ _ (hf l.1) (hk l.2)⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact (mul_le_mul hi hj (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hi)).trans bound
  · rintro ⟨p,q⟩
    change s.val p * v.val q = _
    rw [he,hg,Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

/-- The same finite columns work simultaneously for all tests. -/
def AtOne (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  LinearRows (fun r => r.obj ∈ Words A m) x (2^p)

lemma AtOne.member {A : Alpha K S} {m : ℕ} {x : Obj K S} (h : x ∈ Words A m) :
    AtOne A m x 0 := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  exact ⟨s,Unit,inferInstance,fun _ => s.val,fun _ => 1,rfl,by simp,by simp,fun _ => h⟩

lemma AtOne.test {A : Alpha K S} {m : ℕ} {x : Obj K S} {p : ℝ}
    (h : AtOne A m x p) (c : ℝ) : DualBound (Words A m) c p x := by
  obtain ⟨s,I,_,w,d,rfl,hi,he,hf⟩ := h
  let := Fintype.ofFinite s.X
  exact Tests.ticket (Tests.of_sum s.lay s.val Finset.univ w d (by simpa using hi)
    he (fun j _ => hf j))

/-- A finite subalphabet carrying this expansion. -/
def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ AtOne D m x p

namespace Single

/-- The columns on a single layout are the entire alphabet. The same
linear expansion works at every height. -/
lemma of_columns {A : Alpha K S} {m : ℕ} (hm : 0 < m)
    [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, (m,(Raw.of L (w j)).obj) ∈ A)
    {b : ℝ} (hb : (Fintype.card I : ℝ) ≤ 2^b) :
    Single A m (Raw.of L t).obj b := by
  let F := fun j => (m,(Raw.of L (w j)).obj)
  exact ⟨Set.range F, Set.finite_range _, Set.range_subset_iff.mpr h,
    Raw.of L t,I,inferInstance,w,d,rfl,hb,e,
    fun j => word_single (show F j ∈ Set.range F from Set.mem_range_self _) hm⟩

end Single

/-! ### Descending support on positive words -/

lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]

def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}

lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩

lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _

lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h

lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
