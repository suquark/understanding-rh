module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import Mathlib.Data.Fin.Tuple.Sort
public import RH.Tensor.Layout.CountableOrder

public import RH.Tensor.Comparison.Menus

/-!
# Pulling a comparison back along retractions

A receipt assigns a rational weight to each retraction and bounds
the weighted cost of supplying a letter. For each nonzero supply word,
choose a retraction costing at most its length times the per-letter
bound and balance the letters into blocks. The insertion argument uses this with two retractions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

lemma CertifiedSpan.unmap [Finite S] {x : Obj K S} {V : Set (Obj K S)} {T : Type} [Finite T] {i : S → T} {f : T → S}
    {U : Set (Obj K T)}
    (a : CertifiedSpan (Obj.map i x) U) (hf : Function.LeftInverse f i)
    (g : (Packets U).pre i ⊆ Packets V) : CertifiedSpan x V := by
  intro η hη
  have hp : 0 < η/2 := by positivity
  obtain ⟨A,fa,sub,c,hc,left⟩ := a _ hp
  have bought (l y) (m : (l,y) ∈ A.pre i) : CertifiedSpan y (V^l) :=
    CertifiedSpan.res (g (show (l,y) ∈ (Packets U).pre i from Ready.packets (sub m)))
  obtain ⟨D,fd,valid,d,hd,right⟩ :=
    aggregate (B:=A.pre i) (Alpha.finite_pre fa hf) (fun _ m => (sub m).1) bought _ hp
  refine ⟨D,fd,valid,c+d,add_nonneg hc hd,?_⟩
  intro n H hH
  have p := left n H hH
  rw [←map_pow] at p
  exact ((p.word_unmap hf).trans (right n H hH)).mono Set.Subset.rfl le_rfl (le_of_eq (by ring))

/-- Pull a transaction back to the original sites.
The retraction on the supply may depend on the supply word. -/
lemma CertifiedOrder.word_retract {i : S → S'}
    {A Z : Set (Obj K S)} {Y : Set (Obj K S')}
    (h : CertifiedOrder (Obj.map i '' A) Y)
    [Finite I] [Nonempty I] (f : I → S' → S)
    (hf : ∀ j, Function.LeftInverse (f j) i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → ∃ j, ∃ z ∈ Z^m, z.Res (Obj.map (f j) y)) :
    CertifiedOrder A Z := by
  intro T _ _ r x hx m s z hr
  let d : T → I → T := fun a _ => a
  let e : I → (I → T) → T := fun j u => u j
  have hed (j) : Function.LeftInverse (e j) d := fun _ => rfl
  let b : S' → I → T := fun s j => r (f j s)
  have hr' := hr.map d
  rw [map_mul,map_pow,Obj.map_map] at hr'
  refine (h _ b _ ⟨x,hx,rfl⟩ m (Obj.map d s) (Obj.map d z) ?_).unmap
    (hed Classical.ofNonempty) ?_
  · rw [Obj.map_map,
      show b ∘ i = d ∘ r from funext (fun _ => funext (fun j => congrArg r (hf j _)))]
    exact hr'
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  change w.Res (Obj.map d u) at k
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,z₀,hz₀,hj⟩ := g _ _ hy
  have mvd : Obj.map (e j) (Obj.map b y) = Obj.map r (Obj.map (f j) y) := by
    rw [Obj.map_map,Obj.map_map]
    rfl
  have k' := k.map (e j)
  rw [map_mul,map_pow,mvd,Obj.leftInverse_map (hed j),Obj.leftInverse_map (hed j)] at k'
  refine ⟨_,?_,((Obj.Res.refl _).mul (hj.map r)).trans k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  exact Set.mul_mem_mul rfl ⟨_,hz₀,rfl⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open Filter
open scoped Classical Pointwise

namespace Receipts
variable {K S T I : Type} [Field K]

/-- A table and a rational amount charged for one occurrence of it.
Equal tables with different labels can coexist. -/
abbrev Ticket (K S : Type) [Field K] := Obj K S × Multiplicative ℚ

def cost (a : Ticket K S) : ℚ := a.2.toAdd
lemma cost_mul (a b : Ticket K S) : cost (a*b) = cost a + cost b := rfl
lemma cost_one : cost (1 : Ticket K S) = 0 := rfl

lemma cost_prod {J : Type} (s : Finset J) (a : J → Ticket K S) :
    cost (∏ i ∈ s, a i) = ∑ i ∈ s, cost (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [cost_one]
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,cost_mul,ih]

lemma first_prod {J : Type} (s : Finset J) (a : J → Ticket K S) :
    (∏ i ∈ s, a i).1 = ∏ i ∈ s, (a i).1 :=
  map_prod (MonoidHom.fst (Obj K S) (Multiplicative ℚ)) a s

/-- Each row receives exactly k letters. Place cheaper new letters in
more expensive rows. The row costs then differ by at most D. -/
lemma pack {V : Set (Ticket K S)} {D : ℚ} (hd : 0 ≤ D)
    (cap : ∀ a ∈ V, 0 ≤ cost a ∧ cost a ≤ D)
    {m k : ℕ} {v : Ticket K S} (hv : v ∈ (V ^ m) ^ k) :
    ∃ z : Fin m → Ticket K S, (∀ j, z j ∈ V ^ k) ∧ (∏ j, z j) = v ∧
      ∀ s t, cost (z s) ≤ cost (z t) + D := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero,Set.mem_one] at hv
    subst v
    exact ⟨fun _ => 1,by simp,by simp,by simpa using fun (_ _ : Fin m) => hd⟩
  | succ k ih =>
    rw [pow_succ] at hv
    obtain ⟨v,hv,w,hw,rfl⟩ := hv
    obtain ⟨z,hz,rfl,h⟩ := ih hv
    obtain ⟨y,hy,rfl⟩ := Set.mem_pow_iff_prod.mp hw
    let a := Tuple.sort (fun j => cost (z j))
    let b := Tuple.sort (fun j => OrderDual.toDual (cost (y j)))
    have az : Monotone (fun j => cost (z (a j))) := Tuple.monotone_sort (fun j => cost (z j))
    have byy : Antitone (fun j => cost (y (b j))) :=
      Tuple.monotone_sort (fun j => OrderDual.toDual (cost (y j)))
    refine ⟨fun j => z (a j) * y (b j),fun j => ?_,?_,fun s t => ?_⟩
    · rw [pow_succ]; exact Set.mul_mem_mul (hz _) (hy _)
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp a z, Equiv.prod_comp b y]
    · rw [cost_mul,cost_mul]
      rcases le_total s t with e|e
      · linarith only [az e,(cap _ (hy (b s))).2,(cap _ (hy (b t))).1]
      · linarith only [byy e,h (a s) (a t)]

variable [Fintype I] [Nonempty I]
structure Receipt (i : S → T) (Y : Menu K T) where
  f : I → T → S
  left : ∀ j, Function.LeftInverse (f j) i
  t : I → ℚ
  nn : ∀ j, 0 ≤ t j
  one : ∑ j, t j = 1
  V : Set (Ticket K S)
  fin : V.Finite
  k : ℕ
  D : ℚ
  b : ℚ
  pos : 0 ≤ D
  cap : ∀ a ∈ V, 0 ≤ cost a ∧ cost a ≤ D
  supply : ∀ y ∈ Y, y ≠ 0 → ∃ w : I → Ticket K S, (∀ j, w j ∈ V^k ∧
    (w j).1 = Obj.map (f j) y) ∧ ∑ j, t j * cost (w j) ≤ b

namespace Receipt
variable {i : S → T} {Y : Menu K T} (r : Receipt (I:=I) i Y)

def Z : Menu K S :=
  ⟨insert 1 (Prod.fst '' {a ∈ r.V^r.k | cost a ≤ r.b+r.D}),
    (((Menu.finite_pow r.fin r.k).sep _).image _).insert _,
    ⟨1,Set.mem_insert _ _,one_ne_zero⟩⟩

omit [Nonempty I] in
lemma join (m : ℕ) {v} (hv : v ∈ (Y : Set (Obj K T))^m) (nv : v ≠ 0) :
    ∃ w : I → Ticket K S, (∀ j, w j ∈ (r.V^r.k)^m ∧ (w j).1 = Obj.map (r.f j) v) ∧
      ∑ j, r.t j * cost (w j) ≤ m*r.b := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,Set.mem_one] at hv
    subst v
    exact ⟨fun _ => 1,by simp,by simp [cost_one]⟩
  | succ m ih =>
    rw [pow_succ] at hv
    obtain ⟨u,hu,y,hy,rfl⟩ := hv
    obtain ⟨w,mw,wc⟩ := ih hu (left_ne_zero_of_mul nv)
    obtain ⟨a,ma,ac⟩ := r.supply _ hy (right_ne_zero_of_mul nv)
    refine ⟨fun j => w j * a j, fun j => ?_, ?_⟩
    · rw [pow_succ,map_mul,Prod.fst_mul,(mw j).2,(ma j).2]
      exact ⟨Set.mul_mem_mul (mw j).1 (ma j).1,rfl⟩
    · simp only [cost_mul,mul_add,Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add wc ac

lemma retract {A : Menu K S} (h : R (Menu.map i A) Y) : R A r.Z := by
  change CertifiedOrder ((Menu.map i A) : Set (Obj K T)) Y at h
  rw [coe_map] at h
  refine CertifiedOrder.word_retract h r.f r.left ?_
  intro m v hv
  by_cases nz : v = 0
  · subst v
    refine ⟨Classical.ofNonempty,1,Set.one_mem_pow (Set.mem_insert ..),?_⟩
    rw [map_zero]; exact Obj.Res.zero _
  obtain ⟨w,mw,wc⟩ := r.join m hv nz
  obtain ⟨j,jmin⟩ := Finite.exists_min (fun j => cost (w j))
  have small := (Finset.sum_le_sum (s:=Finset.univ)
    (fun l _ => mul_le_mul_of_nonneg_left (jmin l) (r.nn l))).trans wc
  rw [← Finset.sum_mul,r.one,one_mul] at small
  obtain ⟨mem,eq⟩ := mw j
  rw [←pow_mul,mul_comm,pow_mul] at mem
  obtain ⟨a,ha,e,bound⟩ := pack r.pos r.cap mem
  rw [←e, cost_prod] at small
  refine ⟨j,Obj.map (r.f j) v,Set.mem_pow_iff_prod.mpr
    ⟨fun l => (a l).1, fun l => ?_, by rw [←first_prod, e, eq]⟩,Obj.Res.refl _⟩
  refine Or.inr ⟨a l,⟨ha l,?_⟩,rfl⟩
  have su := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => bound l t)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at su
  exact le_of_mul_le_mul_left (by rw [mul_add]; exact su.trans (add_le_add_left small _))
    (Nat.cast_pos.mpr l.pos)
end Receipt

end Receipts
