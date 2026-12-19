module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Menu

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

/-- Expand k common bits at once into the 2^k constant words. -/
lemma coin_bits [Nonempty S] {n k : ℕ} {V : Set (Obj K S)} {z x : Obj K S}
    (hn : 0 < n) (hz : z ∈ V^n) (rel : (z * (coin K S)^k).Res x) :
    Single (Packets V) n x k := by
  classical
  obtain ⟨r,rfl⟩ := z.exists_rep
  obtain ⟨w,rfl⟩ := x.exists_rep
  rw [coin,Raw.label_pow,← Raw.prod_obj] at rel
  obtain ⟨f,loc,val⟩ := Obj.res_obj.mp rel
  obtain ⟨sum,pure⟩ := shared_slices (J:=Fin k → Fin 2) r w id f loc val
  refine Single.of_columns hn w.lay w.val _ (fun _ => 1) sum ?_ ?_
  · intro j
    exact ⟨r.obj,hz,Obj.res_obj.mpr ⟨_,pure j,fun _ => rfl⟩⟩
  · rw [Real.rpow_natCast]; simp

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

/-! ### Sharp shared-label summation -/

/-! ### Wire prices over a field -/
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
