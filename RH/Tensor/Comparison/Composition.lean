module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Timed

/-!
# TensorPrice: amortized splicing and transactions

This file proves the splicing rule,
and develops properties of transactions preparing for separation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {B C : Alpha K S} {m : ℕ} {x : Obj K S}

/-- At a given height and tolerance choose one block size J. The bound
holds for every sufficiently large number of complete blocks. -/
def AtPrecision (V : Set (Obj K S)) (m : ℕ) (x : Obj K S) (c q : ℕ) : Prop :=
  ∃ D : Alpha K S, D ⊆ Packets V ∧
    ∃ J, 0 < J ∧ ∃ τ, Runs D (m*J) (x^J) c (1/(q:ℝ)) τ

def CertifiedSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c e : ℕ, 0 < c → 0 < e → AtPrecision U 1 x c e

/-- A single input tensor is repeated m times. Distinct input factors
are only needed when one certificate is substituted into another. -/
def CertifiedOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) x, x ∈ U →
    ∀ (m : ℕ) s z, (s * (Obj.map f x)^m).Res z →
      CertifiedSpan z ({s} * (Obj.map f '' V)^m)

lemma CertifiedOrder.map {U V : Set (Obj K S)} (h : CertifiedOrder U V) (f : S → S') :
    CertifiedOrder (Obj.map f '' U) (Obj.map f '' V) := by
  rintro T _ _ g _ ⟨x,hx,rfl⟩ m
  rw [Obj.map_map,Set.image_image,funext (Obj.map_map (K:=K) f g)]
  exact h T _ _ hx m

/-- A nonzero supply gives every coordinate vector at the requested length.
Keep these vectors with the fixed alphabet for the full blocks. -/
lemma Runs.with_basis {V : Set (Obj K S)} {A : Alpha K S} {m τ : ℕ} {z : Obj K S} {c b : ℝ}
    (run : Runs A m z c b τ) (sub : A ⊆ Packets V) (v : Live V) (x : Obj K S) (l : ℕ) :
    ∃ D : Alpha K S, D ⊆ Packets V ∧ Runs D m z c b τ ∧ UnitRows D l x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨y,hy,ny⟩ := v
  let E := fun i : r.X => (l,(Raw.of r.lay (fun j => if j = i then (1:K) else 0)).obj)
  have ok : Set.range E ⊆ Packets V := by
    rintro _ ⟨i,rfl⟩
    exact ⟨y^l,Set.pow_mem_pow hy,Obj.Res.pure (pow_ne_zero _ ny)
      (Layout.pure_eq (M:=r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _))⟩
  refine ⟨A ∪ Set.range E,Set.union_subset sub ok,?_,r,rfl,fun i => Or.inr ⟨i,rfl⟩⟩
  rw [← add_zero b]
  refine run.plug (run.finite.union (Set.finite_range E)) ?_
  intro i w hw hi
  rw [zero_mul]
  exact AtOne.member (word_single (Or.inl hw) hi)

/-- Select all tables before the exponent is known. The short allowance
is 1/r per letter. The long allowance is 1/q per unit of its actual length. -/
lemma Splice.plan {V : Set (Obj K S)} (live : Live V) {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {c : ℕ} (hc : 0 < c) (fb : B.Finite)
    (pos : ∀ p ∈ B, 0 < p.1)
    (paid : ∀ l y, (l,y) ∈ B → 0 < l → ∀ u : ℕ, 0 < u → AtPrecision V l y u q) :
    ∃ D : Alpha K S, D ⊆ Packets V ∧
      ∃ τ, Splice B D c (1/(q:ℝ)) (B.ncard/(r:ℝ)) τ := by
  induction B,fb using Set.Finite.induction_on generalizing c with
  | empty =>
    rw [Set.ncard_empty,Nat.cast_zero,zero_div]
    exact ⟨∅,Set.empty_subset _,0,.nil⟩
  | @insert p B hp fb ih =>
    obtain ⟨l,y⟩ := p
    have hl : 0 < l := pos _ (Set.mem_insert _ _)
    let M := coinBits y*r
    obtain ⟨A,sa,J,hJ,σ,run⟩ := paid l y (Set.mem_insert _ _) hl
      ((c+wordLimit fb)*(M+1)) (by positivity)
    obtain ⟨D,sd,long,short⟩ := run.with_basis sa live y l
    have fee : (coinBits y:ℝ) ≤ 1/r * M := by
      unfold M
      push_cast
      field_simp
      exact le_rfl
    obtain ⟨E,se,τ,tail⟩ := ih (c:=c+wordLimit long.finite) (by positivity)
      (fun p h => pos p (Set.mem_insert_of_mem _ h))
      (fun i z h => paid i z (Set.mem_insert_of_mem _ h))
    rw [Nat.cast_mul, Nat.cast_add] at long
    rw [Nat.cast_add] at tail
    rw [← Set.singleton_union,Set.ncard_union_eq (Set.disjoint_singleton_left.mpr hp)
      (Set.finite_singleton _) fb, Set.ncard_singleton,Nat.cast_add,Nat.cast_one,add_div]
    exact ⟨_,Set.union_subset sd se,_,.step (Nat.cast_pos.mpr hc) (by positivity)
      (by positivity) hl hJ fee fb long.finite short long tail⟩

/-- Split the tolerance evenly between the first comparison, full
blocks of replacement letters and the coordinate expansions. -/
lemma Runs.change {V : Set (Obj K S)} (live : Live V) {c e J : ℕ}
    (hc : 0 < c) (he : 0 < e) (hj : 0 < J)
    (paid : ∀ l y, (l,y) ∈ B → 0 < l → ∀ u : ℕ, 0 < u → AtPrecision V l y u (3*e))
    {τ : ℕ} (test : Runs B J (x^J) c (1/↑(3*e:ℕ)) τ) :
    AtPrecision V 1 x c e := by
  let q := 3*e
  have hq : 0 < q := by unfold q; positivity
  let P := B ∩ {p | 0 < p.1}
  let r := q*P.ncard+1
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨D,s,σ,p⟩ := Splice.plan live hq hr hc
    (test.finite.inter_of_left _) (fun _ hp => hp.2)
    (fun i z hz => paid i z hz.1)
  refine ⟨D,s,J,hj,max τ σ,?_⟩
  rw [one_mul]
  refine (Runs.replace hj test.trim p).weaken le_rfl ?_
  have charge : (P.ncard:ℝ)/r ≤ 1/q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast Nat.le_succ (q*P.ncard)
  calc
    _ ≤ 1/(q:ℝ) + (1/q + 1/q) := add_le_add le_rfl (add_le_add le_rfl charge)
    _ = 1/(e:ℝ) := by unfold q; push_cast; field_simp; ring

variable {U V W : Set (Obj K S)}

lemma CertifiedSpan.zero (V : Set (Obj K S)) : CertifiedSpan 0 V := by
  intro c e hc he
  refine ⟨∅, Set.empty_subset _, 1, one_pos, 0, ?_⟩
  rw [pow_one]
  exact Runs.direct Set.finite_empty (p:=0)
    ⟨Raw.zero K S,Empty,inferInstance,Empty.elim,Empty.elim,rfl,
      by simp,by simp [Raw.zero],fun i => i.elim⟩ (by positivity)

lemma CertifiedSpan.mono (h : CertifiedSpan x U) (g : U ⊆ V) : CertifiedSpan x V := by
  intro c e hc he
  obtain ⟨A,s,t⟩ := h c e hc he
  exact ⟨A,s.trans (Packets.mono g),t⟩

lemma CertifiedSpan.res (h : ∃ y ∈ V, y.Res x) : CertifiedSpan x V := by
  intro c e hc he
  have p : (1,x) ∈ Packets V := show ∃ y ∈ V ^ 1, y.Res x by simpa
  refine ⟨{(1,x)},Set.singleton_subset_iff.mpr p,1,one_pos,0,?_⟩
  rw [pow_one]
  exact Runs.direct (Set.finite_singleton _) (AtOne.member (word_single rfl one_pos))
    (by positivity)

lemma CertifiedSpan.padded (h : CertifiedSpan x (V ^ m)) (hm : 0 < m)
    {q : ℕ} (hq : 0 < q) (c : ℕ) (hc : 0 < c) : AtPrecision V m x c q := by
  obtain ⟨D,g,J,hJ,τ,t⟩ := h (c*m) q (by positivity) hq
  rw [Nat.cast_mul,one_mul] at t
  have inc : 1/(q:ℝ) ≤ 1/q*m :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
  refine ⟨pad m D, ?_, ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · exact ⟨J,hJ,τ,Runs.dilate (c:=(c:ℝ)) (b:=1/(q:ℝ)) hm (t.weaken le_rfl inc)⟩

lemma CertifiedSpan.substitute (h : CertifiedSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → CertifiedSpan y (V ^ m)) :
    CertifiedSpan x V := by
  intro c e hc he
  obtain ⟨B,sb,J,hJ,τ,t⟩ := h c (3*e) hc (by positivity)
  rw [one_mul] at t
  exact Runs.change hl hc he hJ
    (fun l y hy hm => (g l y (sb hy) hm).padded hm (by positivity)) t

/-! ### Transactions -/

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.tx (h : Dominated U V) : CertifiedOrder U V := by
  intro _ _ _ f x hx m s z g
  obtain ⟨y,hy,r⟩ := h hx
  exact CertifiedSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _)
    (Set.pow_mem_pow (Set.mem_image_of_mem _ hy)),
    ((Obj.Res.refl _).mul ((r.map f).pow m)).trans g⟩

lemma CertifiedOrder.of_sub (h : U ⊆ V) : CertifiedOrder U V := (Dominated.of_sub h).tx

lemma CertifiedOrder.smaller {U' : Set (Obj K S)} (h : CertifiedOrder U V) (g : U' ⊆ U) :
    CertifiedOrder U' V := fun T _ _ f x hx => h T f x (g hx)

lemma CertifiedOrder.buy (h : CertifiedOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) :
    CertifiedSpan x V := by
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  simpa only [e,Set.image_id,pow_one,Set.singleton_one,one_mul] using
    h S id x hx 1 1 x (by rw [Obj.map_id,pow_one,one_mul])

/-- Remove the last factor from a word. The remaining word joins the
spectator. Replacing a packet of length b raises that shorter word to
the power n*b, so induction must allow every repetition count. -/
lemma CertifiedOrder.word (h : CertifiedOrder U V) (l : Live V)
    {T : Type} [Finite T] [Nonempty T] (f : S → T) {a : Obj K T}
    (hx : a ∈ (Obj.map f '' U)^m) (n : ℕ) (s z : Obj K T) (r : (s * a^n).Res z) :
    CertifiedSpan z ({s} * (Obj.map f '' V)^(m*n)) := by
  induction m generalizing a n s z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    rw [hx,one_pow,mul_one] at r
    rw [zero_mul,pow_zero,mul_one]
    exact CertifiedSpan.res ⟨s,rfl,r⟩
  | succ m ih =>
    rw [pow_succ] at hx
    obtain ⟨a,ha,_,⟨u,hu,rfl⟩,rfl⟩ := hx
    rw [mul_pow,← mul_assoc] at r
    by_cases hz : z = 0
    · rw [hz]; exact CertifiedSpan.zero _
    refine (h T f u hu n _ _ r).substitute
      ((Live.singleton (left_ne_zero_of_mul (left_ne_zero_of_mul (r.ne hz)))).mul
        ((l.map f).pow _)) ?_
    rintro b y ⟨v,hv,q⟩ _
    change v ∈ ({s*a^n} * _)^b at hv
    rw [mul_pow,Set.singleton_pow,← pow_mul] at hv ⊢
    obtain ⟨_,rfl,w,hw,rfl⟩ := hv
    change ((s*a^n)^b * w).Res y at q
    rw [mul_pow,← pow_mul,mul_right_comm] at q
    refine (ih ha (n*b) (s^b*w) y q).mono ?_
    have len : (m+1)*n*b = n*b + m*(n*b) := by rw [Nat.mul_assoc, Nat.succ_mul, add_comm]
    rw [len,pow_add,← mul_assoc ({s^b} : Set (Obj K T))]
    exact Set.mul_subset_mul (Set.singleton_subset_iff.mpr
      (Set.mul_mem_mul (Set.mem_singleton _) hw)) Set.Subset.rfl

lemma CertifiedOrder.trans (h : CertifiedOrder U V) (g : CertifiedOrder V W) (l : Live W) :
    CertifiedOrder U W := by
  intro T _ _ f x hx m s z r
  by_cases hz : z = 0
  · rw [hz]; exact CertifiedSpan.zero _
  refine (h _ f _ hx m _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow, ← pow_mul] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  simpa only [mul_one] using g.word l f ht 1 _ y (by rwa [pow_one])

lemma CertifiedOrder.mul_right (h : CertifiedOrder U V) (W : Set (Obj K S)) :
    CertifiedOrder (U*W) (V*W) := by
  rintro T _ _ f _ ⟨x,hx,w,hw,rfl⟩ m s z r
  rw [map_mul,mul_pow,mul_comm ((Obj.map f x)^m),← mul_assoc] at r
  refine (h T f x hx m _ _ r).mono ?_
  rw [Set.image_mul,mul_pow,mul_comm ((Obj.map f '' V)^m),← mul_assoc]
  exact Set.mul_subset_mul (Set.singleton_subset_iff.mpr
    (Set.mul_mem_mul (Set.mem_singleton _) (Set.pow_mem_pow (Set.mem_image_of_mem _ hw))))
    Set.Subset.rfl

lemma CertifiedOrder.union (h : CertifiedOrder U W) (g : CertifiedOrder V W) :
    CertifiedOrder (U ∪ V) W := by
  rintro T _ _ f x (hx|hx)
  · exact h T f x hx
  · exact g T f x hx

/-- Apply a fixed restriction to a finite sum with a common spectator.
Each summand needs one admissible packet at length n. -/
lemma Single.through {J : Type} [Fintype J] {n : ℕ} (hn : 0 < n)
    (r : Raw K S) (t : J → r.X → K) (e : ∀ i, r.val i = ∑ j, t j i)
    {z x : Obj K S} (rel : (z*r.obj).Res x)
    (tickets : ∀ j, ∃ y, z*y ∈ V^n ∧ y.Res (Raw.of r.lay (t j)).obj) :
    Single (Packets V) n x (bits J) := by
  obtain ⟨s,rfl⟩ := z.exists_rep
  obtain ⟨u,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite (s.prod r).X
  rw [← Raw.prod_obj,Obj.res_obj,Layout.res_iff] at rel
  obtain ⟨a,ha,eq⟩ := rel
  let part (j : J) : (s.prod r).X → K := tmul s.val (t j)
  let out (j : J) (i : u.X) := ∑ k, part j k * a (k,i)
  have all (k : (s.prod r).X) : (s.prod r).val k = ∑ j, part j k := by
    change s.val k.1 * r.val k.2 = ∑ j, s.val k.1 * t j k.2
    rw [e,Finset.mul_sum]
  refine Single.of_columns hn u.lay u.val out (fun _ => 1) ?_ ?_ (card_le_rpow_bits J)
  · intro i
    rw [eq]
    simp only [one_mul,out]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact (congrArg (· * a (k,i)) (all k)).trans (Finset.sum_mul ..)
  · intro j
    obtain ⟨y,hy,p⟩ := tickets j
    have pay : (s.obj*y).Res (Raw.of (s.prod r).lay (part j)).obj :=
      (Obj.Res.refl _).mul p
    exact ⟨_,hy,pay.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
