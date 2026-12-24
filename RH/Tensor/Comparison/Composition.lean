module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Aggregate

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Classical Pointwise
variable {K S S' I X : Type} [Field K]

variable {m : ℕ} {x : Obj K S}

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

variable {U V W : Set (Obj K S)}

lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩

lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩

lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩

lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩

def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.tx (h : Dominated U V) : CertifiedOrder U V := by
  intro _ _ _ f x hx m s z g
  obtain ⟨y,hy,r⟩ := h hx
  exact CertifiedSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _)
    (Set.pow_mem_pow (Set.mem_image_of_mem _ hy)),
    ((Obj.Res.refl _).mul ((r.map f).pow m)).trans g⟩

lemma CertifiedOrder.of_sub (h : U ⊆ V) : CertifiedOrder U V := (Dominated.of_sub h).tx

lemma CertifiedOrder.buy (h : CertifiedOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) :
    CertifiedSpan x V := by
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  simpa only [e,Set.image_id,pow_one,Set.singleton_one,one_mul] using
    h S id x hx 1 1 x (by rw [Obj.map_id,pow_one,one_mul])

/-- Remove the last factor from a word. The remaining word joins the
spectator. Replacing a packet of length b raises that shorter word to
the power n*b, so induction must allow every repetition count. -/
lemma CertifiedOrder.word (h : CertifiedOrder U V)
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
    refine (h T f u hu n _ _ r).substitute ?_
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

lemma CertifiedOrder.trans (h : CertifiedOrder U V) (g : CertifiedOrder V W) :
    CertifiedOrder U W := by
  intro T _ _ f x hx m s z r
  refine (h _ f _ hx m _ _ r).substitute ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow, ← pow_mul] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  simpa only [mul_one] using g.word f ht 1 _ y (by rwa [pow_one])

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
