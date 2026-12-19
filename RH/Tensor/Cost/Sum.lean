module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price
public import RH.Tensor.Comparison.Menus
public import RH.Tensor.Cost.Basic
public import RH.Prices.Rules.IResAPI
public import RH.Prices.Rules.BlockRestrictions
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {Y J : Type}

section

variable [Finite I] [Finite J] [Finite X] [Finite Y]

namespace Raw
variable (K)

/-- Forgetting sites; as in Price.Width. -/
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)

/-- Both conventions for a bit give exactly the same tensor. -/
lemma binary_label (f : I → S) :
    (label K f (Fin 2)).obj = (label K f Bool).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.arrowCongr (Equiv.refl I) finTwoEquiv, ?_, ?_⟩)
  · exact fun _ _ _ h i t => congrArg finTwoEquiv (h i t)
  · intro x
    change shared I (Fin 2) K x = shared I Bool K (fun i => finTwoEquiv (x i))
    simp [shared]

lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf

lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e

lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]

lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]

end Raw
end

lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]

/-! ### Shared selection -/

section Sum
variable [Finite I] [Finite X]

/-- The terms selected by a Boolean word. -/
def onePositions {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun j => f j

def countOnes {n : ℕ} (f : Fin n → Bool) : Fin (n+1) :=
  ⟨(onePositions f).card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (onePositions f))⟩

abbrev BinaryWords {n : ℕ} (r : Fin (n+1)) := {f : Fin n → Bool // countOnes f = r}

@[to_additive]
lemma prod_positions {M : Type*} [CommMonoid M] {n : ℕ} (v : Fin n → Bool → M) (f : Fin n → Bool) :
    ∏ i, v i (f i) = (∏ i ∈ onePositions f, v i true) * ∏ i ∈ (onePositions f)ᶜ, v i false := by
  rw [← Finset.prod_mul_prod_compl (onePositions f) (fun i => v i (f i))]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [show f i = true by simpa [onePositions] using hi]
  · exact Finset.prod_congr rfl fun i hi => by rw [show f i = false by simpa [onePositions] using hi]

lemma sum_bool_word {M : Type*} [AddCommMonoid M] (v : Bool → M) {n : ℕ} (f : Fin n → Bool) :
    ∑ i, v (f i) = (countOnes f).val • v true + (n-(countOnes f).val) • v false := by
  simpa only [Finset.sum_const,Finset.card_compl,Fintype.card_fin,countOnes] using
    sum_positions (fun _ => v) f

/-- The r-th coefficient of the n-fold tensor power of B + zA. -/
def binaryPart (v : Bool → X → K) {n : ℕ} (r : Fin (n+1)) :=
  ∑ f : BinaryWords r, tpi (fun i => v (f.val i))

omit [Finite X] in
lemma sum_parts (v : Bool → X → K) (n : ℕ) (x : Fin n → X) :
    tpow (∑ i, v i) n x = ∑ r : Fin (n+1), binaryPart v r x := by
  simp only [tpow_apply,binaryPart,Finset.sum_apply]
  exact (Fintype.prod_sum (fun i k => v k (x i))).trans
    (Fintype.sum_fiberwise countOnes (fun f => tpi (fun i => v (f i)) x)).symm

namespace BinaryWords
theorem inhabited {n : ℕ} (r : Fin (n+1)) : Nonempty (BinaryWords r) := by
  obtain ⟨s,_,h⟩ := Finset.exists_subset_card_eq (s:=Finset.univ (α:=Fin n))
    (n:=r.val) (by simpa using Nat.le_of_lt_succ r.isLt)
  let f (i : Fin n) := decide (i ∈ s)
  have e : onePositions f = s := by ext i; simp [onePositions,f]
  exact ⟨f, Fin.ext (by simp [countOnes,e,h])⟩

def select {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k) (x : Fin n → X) :
    Fin k → X := fun i => x (s.orderEmbOfFin h i)

omit [Finite X] in
private lemma prod_select {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k)
    (x : Fin n → X) (T : X → K) :
    tpow T k (select s h x) = ∏ i ∈ s, T (x i) := by
  let e : Fin k ≃ ↥s := (s.orderIsoOfFin h).toEquiv
  rw [tpow_apply]
  exact (Fintype.prod_equiv e (fun i => T (select s h x i)) (fun i => T (x i.val)) (fun _ => rfl)).trans
    (Finset.prod_attach s (fun i => T (x i)))

/-- Read the true positions in increasing order, then the false positions. -/
def read {n : ℕ} {r : Fin (n+1)} (a : BinaryWords r) (x : Fin n → X) :
    (Fin r.val → X) × (Fin (n-r.val) → X) :=
  let h : (onePositions a.val).card = r.val := congrArg Fin.val a.property
  (select _ h x, select (onePositions a.val)ᶜ (by rw [Finset.card_compl,Fintype.card_fin,h]) x)

omit [Finite X] in
theorem split_word {n : ℕ} {r : Fin (n+1)} (w : Bool → X → K) (a : BinaryWords r) :
    tpi (fun i => w (a.val i)) =
      tmul (tpow (w true) r.val) (tpow (w false) (n-r.val)) ∘ read a := by
  funext x
  have h : (onePositions a.val).card = r.val := congrArg Fin.val a.property
  have hc : ((onePositions a.val)ᶜ).card = n-r.val := by
    rw [Finset.card_compl,Fintype.card_fin,h]
  rw [tpi_apply]
  exact (prod_positions (fun i b => w b (x i)) a.val).trans
    (congrArg₂ (·*·) (prod_select _ h x (w true)) (prod_select _ hc x (w false))).symm

omit [Finite X] in
lemma local_read {n : ℕ} (L : Layout S X) {r : Fin (n+1)} (a : BinaryWords r) :
    (L.pow n).Local ((L.pow r.val).prod (L.pow (n-r.val))) (read a) := by
  intro i x y eq
  exact ⟨fun _ => eq _, fun _ => eq _⟩

/-- This tensor has r copies of the first input, n−r of the second,
and the original placement g of the n common bits. -/
abbrev source (L : Layout S X) (g : I → S) (w : Bool → X → K)
    {n : ℕ} (r : Fin (n+1)) : Raw K S :=
  (Raw.of ((L.pow r.val).prod (L.pow (n-r.val)))
    (tmul (tpow (w true) r.val) (tpow (w false) (n-r.val)))).prod
    (Raw.label K g (Fin n → Bool))

/-- The coefficients do not use the field or the entries of either input. -/
def entry (L : Layout S X) (g : I → S) {n : ℕ} (r : Fin (n+1)) :
    ((((Fin r.val → X) × (Fin (n-r.val) → X)) × (I → Fin n → Bool)) × (Fin n → X)) → ℤ :=
  let := Fintype.ofFinite I
  Layout.selector g (⟨Subtype.val,Subtype.val_injective⟩ :
    BinaryWords r ↪ (Fin n → Bool)) read ((L.pow r.val).prod (L.pow (n-r.val)))

/-- One integer matrix gives this coefficient, at every place. -/
lemma restrict (L : Layout S X) (g : I → S) (h : L.supp ⊆ Set.range g)
    (w : Bool → X → K) {n : ℕ} (r : Fin (n+1)) :
    let A := source L g w r
    (A.lay.prod (L.pow n)).Pure (entry L g r) ∧
    ∀ x, binaryPart w r x = ∑ᶠ t, A.val t * (entry L g r (t,x) : K) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  let M := (L.pow r.val).prod (L.pow (n-r.val))
  have sub : M.supp ⊆ Set.range g :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((L.supp_pow _).trans h) ((L.supp_pow _).trans h))
  let T := tmul (tpow (w true) r.val) (tpow (w false) (n-r.val))
  have same : binaryPart w r = ∑ i : BinaryWords r, T ∘ read i :=
    Fintype.sum_congr _ _ (split_word w)
  let tag : BinaryWords r ↪ (Fin n → Bool) := ⟨Subtype.val, Subtype.val_injective⟩
  rw [same]
  exact ⟨Layout.selector_pure g tag read (local_read L), Layout.selector_sum g tag read sub T⟩

/-- Group the n shared bits without changing either input resource. -/
lemma tagged (L : Layout S X) (g : I → S) (w : Bool → X → K) {n : ℕ} (r : Fin (n+1)) :
    ((Raw.of L (w true)).obj * (Raw.label K g Bool).obj)^r.val *
      ((Raw.of L (w false)).obj * (Raw.label K g Bool).obj)^(n-r.val) =
    (source L g w r).obj := by
  unfold source
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt),
    Raw.label_pow,← Raw.power_obj,← Raw.power_obj,← Raw.prod_obj,← Raw.prod_obj]

end BinaryWords

/-- The common n-bit label selects a permutation of the same r copies of A
and n-r copies of B. Both the tensor comparison and its integer grades use
this coefficient, including the two end coefficients. -/
lemma binaryPart_res (L : Layout S X) (t : Bool → X → K) (g : I → S)
    (h : L.supp ⊆ Set.range g) {n : ℕ} (r : Fin (n+1)) :
    (((Raw.of L (t true)).obj * (Raw.label K g Bool).obj)^r.val *
     ((Raw.of L (t false)).obj * (Raw.label K g Bool).obj)^(n-r.val)).Res
       (Raw.of (L.pow n) (binaryPart t r)).obj := by
  rw [BinaryWords.tagged L g t r,Obj.res_obj]
  obtain ⟨pure,eq⟩ := BinaryWords.restrict L g h t r
  exact ⟨_,pure.hom (Int.castRingHom K),eq⟩

lemma sum_at (L : Layout S X) (t : Bool → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj ∈ V)
    (f : S → S') (m : ℕ) (s z : Obj K S')
    (r : (s * (Obj.map f (Raw.of L (∑ j, t j)).obj)^m).Res z) (n : ℕ) (hn : 0 < n) :
    Single (Packets ({s} * (Obj.map f '' V)^m)) n (z^n) (bits (Fin (m*n+1))) := by
  let A := (Raw.of L (∑ j, t j)).power (m*n)
  have rel : (s^n*(A.map f).obj).Res (z^n) := by
    rw [Raw.map_obj,show A.obj = (Raw.of L (∑ j, t j)).obj^(m*n) from Raw.power_obj ..,
      map_pow,pow_mul,←mul_pow]
    exact r.pow n
  refine Single.through hn (A.map f) (binaryPart t (n:=m*n)) (sum_parts t _) rel ?_
  intro i
  refine ⟨_,?_,(binaryPart_res L t g h i).map f⟩
  rw [mul_pow,Set.singleton_pow,← pow_mul,←Set.image_pow]
  apply Set.mul_mem_mul (show s^n ∈ ({s^n} : Set _) from rfl)
  refine ⟨_,?_,rfl⟩
  have zh := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
  have mem := Set.mul_mem_mul (Set.pow_mem_pow (n:=i.val) (hV true))
    (Set.pow_mem_pow (n:=m*n-i.val) (hV false))
  rwa [← pow_add, zh] at mem

/-- Expand one power J. The m*J+1 possible counts of the first summand
fit the budget. The same finite alphabet then handles all multiples of J. -/
lemma tx_sum (L : Layout S X) (t : Bool → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S))
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj ∈ V) :
    CertifiedOrder {(Raw.of L (∑ j, t j)).obj} V := by
  rintro T _ _ f _ rfl m s z r c k hc hk
  let J := polyLength m 1 k
  have pos : 0 < J := polyLength_pos ..
  obtain ⟨D,fin,sub,test⟩ := sum_at L t g h V hV f m s z r J pos
  refine ⟨D,sub,J,pos,0,?_⟩
  rw [one_mul]
  refine Runs.direct fin test ?_
  rw [bits_le_iff,Fintype.card_fin,Nat.mul_comm m]
  simpa only [pow_one] using (poly_at m (d:=1) (n:=J) hk le_rfl)

end Sum
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
