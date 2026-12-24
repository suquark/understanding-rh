module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Menu
public import RH.Tensor.Comparison.Codes

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open Filter Topology
open scoped Classical Pointwise
variable {K S S' I X Y J : Type} [Field K]

/-- A codeword for a full coordinate is read at every site.
The first copy carries the value. The other copies check that coordinate. -/
lemma Raw.coded [Finite I] [Finite J] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) (e : r.X ↪ J) :
    (label K g J).obj.Res r.obj := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite r.X
  rcases isEmpty_or_nonempty I with empty|full
  · let x := Classical.arbitrary r.X
    have : Nonempty J := ⟨e x⟩
    refine Obj.Res.pure (Raw.label_ne K g J) ((r.lay.pure_const (r.val x)).congr fun y => ?_)
    exact congrArg r.val (r.lay.separate fun s =>
      r.lay.rel_of_notMem (fun m => (hr m).elim fun i _ => isEmptyElim i) x y)
  let a := Classical.arbitrary I
  let B := (Layout.shared g J).prod r.lay
  let f (j : r.X) (_ : r.X) := j
  let z (u : (I → J) × r.X) := ((u.2,u.1),u.2)
  have hz : B.Local ((r.lay.prod (Layout.shared g J)).prod r.lay) z :=
    fun _ _ _ h => ⟨⟨h.2,h.1⟩,h.2⟩
  have pure := Layout.selector_pure g e f (fun j => r.lay.local_const r.lay j)
  let c (j : J) := r.val (Function.invFun e j)
  have val : B.At (g a) (fun u => c (u.1 a)) := fun _ _ h => congrArg c (h.1 a rfl)
  apply Obj.res_obj.mpr
  change (Layout.shared g J).Res (shared I J K) r.lay r.val
  rw [Layout.res_iff]
  refine ⟨_, val.pure.mul (((pure.pull hz).hom (Int.castRingHom K))), ?_⟩
  intro x
  rw [Layout.sum_shared_mul]
  simp only [Layout.selector,z,ite_eq_left full,Layout.selector_visible g e f hr]
  simp [c,f,Function.leftInverse_invFun e.injective _]

lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj :=
  r.coded g hr (Function.Embedding.refl _)

/-! ### The power unit and comparison -/

def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj

section Compare

variable [Finite S]

lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _

/-- The logarithm of the number of entries bounds the number
of common binary indices. No waiting time is needed. -/
lemma coin_fits (x : Obj K S) : ((coin K S)^(coinBits x)).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z]; exact Obj.Res.zero _
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  let := Fintype.ofFinite r.X
  rw [coin,Raw.label_pow]
  have size : Fintype.card r.X ≤ Fintype.card (Fin (coinBits r.obj) → Fin 2) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    change Fintype.card r.X ≤ 2^ (if r.obj = 0 then 0 else Nat.clog 2 (Nat.card r.X))
    rw [ite_eq_right z,Nat.card_eq_fintype_card]
    exact Nat.le_pow_clog (by decide : 1<2) _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  exact r.coded id (by simp) e

/-- A shared label forces the same value x at every site. Sum over x,
keeping the local factors in their original coefficient system: the
ground field for a general restriction, integers for a zero-one mask. -/
lemma shared_slices [Nonempty S] {J R : Type} [Fintype J] [CommMonoid R]
    (r w : Raw K S) (read : R → K)
    (f : (r.X × (S → J)) × w.X → R)
    (loc : ((r.prod (Raw.label K (id : S → S) J)).lay.prod w.lay).Pure f)
    (val : ∀ j, w.val j = ∑ᶠ t : r.X × (S → J),
      (r.val t.1 * shared S J K t.2) * read (f (t,j))) :
    let slice (x : J) (v : r.X × w.X) := f ((v.1,fun _ => x),v.2)
    let row (x : J) (j : w.X) := ∑ᶠ i, r.val i * read (slice x (i,j))
    (∀ j, w.val j = ∑ x, (1:K) * row x j) ∧
    (∀ x, (r.lay.prod w.lay).Pure (slice x)) := by
  classical
  intro slice row
  constructor
  · intro j
    let _ := Fintype.ofFinite S
    let _ := Fintype.ofFinite r.X
    rw [val,finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
    simp only [one_mul,row,finsum_eq_sum_of_fintype]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc,mul_left_comm (r.val i)]
    rw [Layout.sum_shared_mul]
  · intro x
    exact loc.pull (M:=r.lay.prod w.lay) (f:=fun v => ((v.1,fun _ => x),v.2))
      (fun i _ _ u => ⟨⟨u.1,(Raw.label K (id : S → S) J).lay.refl i _⟩,u.2⟩)

/-- Expose the k common bits in the binary image of each input.
The m inputs have exactly 2^(k*m) joint assignments. -/
lemma common_bits [Nonempty S] {b k m : ℕ} {V : Set (Obj K S)} {y : Obj K S}
    (hb : 0 < b) (hy : (m,y) ∈ Ready (V^b * {(coin K S)^k})) :
    Single (Ready V) (b*m) y (↑(k*m:ℕ)) := by
  obtain ⟨hm,v,s,hv,e,h⟩ := hy
  change v.obj ∈ (V^b * {(coin K S)^k})^m at hv
  rw [mul_pow,← pow_mul,Set.singleton_pow,← pow_mul,coin,Raw.label_pow] at hv
  obtain ⟨z,hz,_,rfl,eq⟩ := hv
  obtain ⟨r,rfl⟩ := z.exists_rep
  let X := Fin (k*m) → Fin 2
  let u := Raw.label K (id : S → S) X
  have same : (r.prod u).obj = v.obj := by rw [Raw.prod_obj]; exact eq
  obtain ⟨f,loc,bd,val⟩ := h.reindex same (u:=s) rfl
  obtain ⟨split,pure⟩ := shared_slices (J:=X) r s (Int.castRingHom K) f loc val
  have pos := Nat.mul_pos hb (show 0 < m from hm)
  rw [← show s.obj = y from e]
  refine Single.of_columns pos s.lay s.val _ _ split ?_ ?_
  · exact fun x => ⟨pos,r,_,hz,rfl,_,pure x,fun _ => bd _,fun _ => rfl⟩
  · rw [Real.rpow_natCast]
    simp [X]

/-- Keep all binary columns from the finitely many letters. For a word of
length n the number of choices for the exposed labels is 2^(h*n). -/
theorem Ready.recode [Nonempty S] {V : Set (Obj K S)} {A : Alpha K S} {b h : ℕ}
    (hb : 0 < b) (fa : A.Finite) (sub : A ⊆ Ready (V^b * {(coin K S)^h})) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ Ready V ∧ ∀ n y, y ∈ Words A n →
      AtOne D (b*n) y (↑(h*n:ℕ)) := by
  let _ : Finite A := fa
  have buy (i : A) : Single (Ready V) (b*i.val.1) i.val.2 (↑(h*i.val.1:ℕ)) :=
    common_bits hb (sub i.property)
  choose E fin ok row using buy
  refine ⟨⋃ i, E i,Set.finite_iUnion fin, Set.iUnion_subset ok, ?_⟩
  intro n y hy
  refine word_induction (p:=fun n y => AtOne _ (b*n) y (↑(h*n:ℕ))) hy ?_ ?_ ?_
  · rw [mul_zero,mul_zero,Nat.cast_zero]
    exact AtOne.member word_one
  · intro i y _ m
    obtain ⟨s,J,_,w,d,eq,card,sum,cols⟩ := row ⟨(i,y),m⟩
    exact ⟨s,J,inferInstance,w,d,eq,card,sum,fun j =>
      words_mono (Set.subset_iUnion _ _) (cols j)⟩
  · intro i x j y p q
    rw [mul_add,mul_add,Nat.cast_add]
    exact p.mul q

/-- The h shared bits and one bit for the word comparison give exactly
one bit per e letters, at every sufficiently large multiple of e*(h+1). -/
lemma CertifiedSpan.payment [Nonempty S] {e h c : ℕ} {x : Obj K S} {V : Set (Obj K S)}
    (test : CertifiedSpan (x^(e*(h+1))) (V^(e*(h+1)) * {(coin K S)^h}))
    (he : 0 < e) :
    let b := e*(h+1)
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ Ready V ∧ ∃ τ : ℕ, ∀ n ≥ τ,
      DualBound (Words D (b*n)) ((c:ℝ)*(b*n:ℕ)) (1/(e:ℝ)*(b*n:ℕ)) (x^(b*n)) := by
  let b := e*(h+1)
  have hb : 0 < b := Nat.mul_pos he (Nat.succ_pos _)
  obtain ⟨A,fa,sa,τ,checks⟩ := test.cheap (↑(c*b:ℕ)) 1 (by positivity) one_pos
  obtain ⟨D,fd,sd,rows⟩ := Ready.recode hb fa sa
  refine ⟨D,fd,sd,τ,?_⟩
  intro n hn
  have pay := (checks n hn).trans fun y hy => (rows n y hy).test _
  rw [one_mul,←pow_mul,Nat.cast_mul,mul_assoc (c:ℝ),←Nat.cast_mul] at pay
  refine pay.mono Set.Subset.rfl le_rfl (le_of_eq ?_)
  push_cast
  field_simp
  ring

end Compare

/-! ### Motion

Given separating functions that work concurrently as local
observables in the old and new layouts, ship all of them.
-/

lemma relay_legs {E : I → Type} [Finite X] [Fintype I] [∀ i, Finite (E i)] (t : X → K)
    (L M : Layout S X)
    (c : ∀ i : I, X → E i) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) (E i)).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) (E i)
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)

lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj :=
  relay_legs (E:=fun _ => Y) t L M c a b hold hnew hsep




end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
