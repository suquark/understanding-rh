-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Profiles.CodeCheck
public import RH.Geometry.Sharing.Bounds.PaperBinary

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

abbrev Money (K : Type) [Field K] := Obj K Plane → ℝ
abbrev Cost (K : Type) [Field K] := Money K → ℝ
def height (x : Obj K S) (p : Money K) := p (Obj.map (Subtype.val : S → Plane) x) * log 2
def signed (v : FinPlace K) (x : Obj K S) := (topOrder v x : ℝ) * log v.step

variable {v : FinPlace K} {G : Filter (Money K)} {A B : Type} [Finite A] [Finite B]
    {r s : Cost K} {x y : Obj K S}

def price (S : Finset Plane) (p : Money K) := p (Width.tag K S Bool) * log 2

/-- Each local calculation uses one positive unit. The positions and the
underlying geometric row are unchanged. Only the four homogeneous price
rules below are used in the local tree calculation. -/
def inCurrency (Z : Kit K) : Filter (Money K) :=
  ⨆ a : {q : ℚ // 0 < q}, Filter.map (fun p i => p i / (a.val : ℝ)) (paper Z)

namespace Currency
omit [NumberField K]
variable (Z : Kit K)

lemma one : ∀ᶠ p in inCurrency Z, p 1 = 0 := by
  apply eventually_iSup.mpr
  intro a
  rw [eventually_map]
  filter_upwards [paper_one Z] with p hp
  simp [hp]

lemma mul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ p in inCurrency Z, p (x*y) = p x+p y := by
  apply eventually_iSup.mpr
  intro a
  rw [eventually_map]
  filter_upwards [paper_mul Z hx hy] with p h
  rw [h,add_div]

lemma res {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ p in inCurrency Z, p y ≤ p x := by
  apply eventually_iSup.mpr
  intro a
  rw [eventually_map]
  filter_upwards [paper_res Z h] with p hp
  exact div_le_div_of_nonneg_right hp (Rat.cast_nonneg.mpr a.prop.le)

end Currency

namespace LeafCut

/-- Once each map has been applied, every leaf has the format of the sum. -/
inductive Tree (A : Type) where
  | leaf (X : A)
  | join (l r : Tree A)

def value : Tree (A → K) → A → K
  | .leaf X => X
  | .join l r => value l + value r

/-- Each binary addition on a path costs the price of one common bit. -/
def paid (v : FinPlace K) (L : Layout S A) (p : Money K) (b : ℝ) :
    Tree (A → K) → Prop
  | .leaf X => X ≠ 0 → height (Raw.of L X).obj p + signed v (Raw.of L X).obj ≤ b
  | .join l r => paid v L p (b - price S p) l ∧ paid v L p (b - price S p) r

variable {L : Layout S A} {M : Layout S B} {X : A → K} {p : Money K}

lemma paid.mono {a : Tree (A → K)} {b c : ℝ} (h : paid v L p b a) (le : b ≤ c) :
    paid v L p c a := by
  induction a generalizing b c with
  | leaf X => exact fun nz => (h nz).trans le
  | join l r hl hr =>
    exact ⟨hl h.1 (sub_le_sub le le_rfl),hr h.2 (sub_le_sub le le_rfl)⟩

/-- Choose the family before the prices. A single tree then works at every precision. -/
def Family (v : FinPlace K) (L : Layout S A) (X : A → K)
    (G : Filter (Money K)) (r : Cost K) : Prop :=
  ∃ C : Finset (Tree (A → K)), ∀ᶠ p in G, ∃ a ∈ C, value a = X ∧ paid v L p (r p) a

def transform (f : (A → K) → B → K) : Tree (A → K) → Tree (B → K)
  | .leaf U => .leaf (f U)
  | .join l r => .join (transform f l) (transform f r)

/-- A linear operation acts separately on each leaf. Its cost is paid once per path. -/
theorem Family.map (h : Family v L X G r) (f : (A → K) → B → K)
    (sum : ∀ U V, f (U + V) = f U + f V) (d : Cost K)
    (cost : ∀ U, ∀ᶠ p in G, f U ≠ 0 → U ≠ 0 ∧
      height (Raw.of M (f U)).obj p + signed v (Raw.of M (f U)).obj ≤
        height (Raw.of L U).obj p + signed v (Raw.of L U).obj + d p) :
    Family v M (f X) G (fun p => r p + d p) := by
  have eq (a : Tree (A → K)) : value (transform f a) = f (value a) := by
    induction a with
    | leaf => rfl
    | join l r hl hr => rw [transform,value,hl,hr,value,sum]
  have path (a : Tree (A → K)) :
      ∀ᶠ p in G, ∀ b, paid v L p b a → paid v M p (b + d p) (transform f a) := by
    induction a with
    | leaf U =>
      filter_upwards [cost U] with p c b pay nz
      obtain ⟨n,le⟩ := c nz
      exact le.trans (add_le_add_left (pay n) _)
    | join l r hl hr =>
      filter_upwards [hl,hr] with p left right b pay
      rw [transform,paid,show b + d p - price S p = b - price S p + d p by ring]
      exact ⟨left _ pay.1,right _ pay.2⟩
  obtain ⟨C,ok⟩ := h
  refine ⟨C.image (transform f),?_⟩
  filter_upwards [ok,(eventually_all_finset C).mpr (fun a _ => path a)] with p win all
  obtain ⟨a,ha,rfl,pay⟩ := win
  exact ⟨_,Finset.mem_image_of_mem _ ha,eq a,all a ha _ pay⟩

end LeafCut

def Credit (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) : Prop :=
  ∀ (I : Type) [Finite I] (L : Layout S I) (T : I → K), x = (Raw.of L T).obj →
    LeafCut.Family v L T G r

theorem zero (v : FinPlace K) (G : Filter (Money K)) (r : Cost K) :
    Credit G v (0 : Obj K S) r := by
  intro I _ L T e
  rw [show T = 0 from Raw.obj_zero.mp e.symm]
  exact ⟨{.leaf 0},Eventually.of_forall fun _ => ⟨.leaf 0,Finset.mem_singleton_self _,rfl,
    fun nz => (nz rfl).elim⟩⟩

theorem adapt {L : Layout S A} {T : A → K} (pay : LeafCut.Family v L T G r) :
    Credit G v (Raw.of L T).obj r := by
  intro B _ M V e
  rcases Raw.obj_eq.mp e.symm with ⟨i,li,ti⟩ | ⟨z,_⟩
  · rw [show V = T ∘ i from funext ti]
    have eq (U : A → K) : (Raw.of M (U ∘ i)).obj = (Raw.of L U).obj :=
      Raw.obj_eq.mpr (.inl ⟨i,li,fun _ => rfl⟩)
    have cost (U : A → K) : ∀ᶠ p in G, U ∘ i ≠ 0 → U ≠ 0 ∧
        height (Raw.of M (U ∘ i)).obj p + signed v (Raw.of M (U ∘ i)).obj ≤
        height (Raw.of L U).obj p + signed v (Raw.of L U).obj + 0 := by
      refine Eventually.of_forall fun p nz => ⟨fun h => nz (by simp [h]),?_⟩
      rw [eq,add_zero]
    simpa only [add_zero] using pay.map (fun U => U ∘ i) (fun _ _ => rfl) (fun _ => 0) cost
  exact zero v G r _ M V (Raw.obj_zero.mpr z).symm

theorem Credit.weaken (h : Credit G v x r) (sub : ∀ᶠ p in G, r p ≤ s p) :
    Credit G v x s := by
  intro I _ L T eq
  obtain ⟨C,ok⟩ := h _ L T eq
  refine ⟨C,?_⟩
  filter_upwards [ok,sub] with p atp le
  obtain ⟨a,i,e,b⟩ := atp
  exact ⟨_,i,e,b.mono le⟩

theorem unit (v : FinPlace K) {Z : Kit K} (base : G ≤ inCurrency Z) :
    Credit G v (1 : Obj K S) (fun _ => 0) := by
  let L := Layout.subsingle (↥S) Unit
  let T := fun _ : Unit => (1:K)
  apply adapt (L:=L) (T:=T)
  refine ⟨{.leaf T},?_⟩
  filter_upwards [(Currency.one Z).filter_mono base] with p hp
  refine ⟨.leaf T,Finset.mem_singleton_self _,rfl,fun _ => ?_⟩
  change height (1 : Obj K S) p + signed v (Raw.of L T).obj ≤ 0
  rw [height,map_one,hp,zero_mul,signed,topOrder_of]
  simp [T]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
