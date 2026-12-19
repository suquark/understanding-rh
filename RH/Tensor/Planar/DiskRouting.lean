module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorSpec
public import RH.Tensor.Planar.DiskEuler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

Keep only the parent edges and traverse the tree in port order. The
resulting single cycle gives the boundary order. Take the prefix sums
on this cycle. Their differences around each vertex give the required
flow, and opposite ends of each tree edge cancel in the area formula.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

theorem sum_map_ite_filter {α M : Type} [AddMonoid M]
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → M) :
    (l.map (fun a => if p a then f a else 0)).sum =
      ((l.filter (p ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem area_map_ite_filter {α : Type}
    (p : α → Prop) [DecidablePred p] (l : List α) (f : α → Plane) :
    area (l.map (fun a => if p a then f a else 0)) =
      area ((l.filter (p ·)).map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, area_cons, ih, sum_map_ite_filter]
    by_cases h : p a <;> simp [h,area_cons]

namespace Tour

open Euler Separator.Parent
open scoped Classical

variable {M : ℕ} (G : Map V) (p : V → Label M)

/-- Retain precisely the edges recorded by a child at its parent port.
All other ports become fixed points of the new pairing. -/
def tree : Map V where
  flip d := if sends (p d.1) d.2 ∨ sends (p (G.flip d).1) (G.flip d).2 then G.flip d else d
  involutive := by
    intro d
    by_cases h : sends (p d.1) d.2 ∨ sends (p (G.flip d).1) (G.flip d).2
    · simp only [ite_eq_left h,flip_flip, ite_eq_left (Or.symm h)]
    · simp only [ite_eq_right h]

theorem retained {d : Dart V} (h : sends (p (G.flip d).1) (G.flip d).2) :
    (tree G p).flip d = G.flip d := ite_eq_left (.inr h)

theorem fixed {d : Dart V} (h : G.flip d = d) : (tree G p).flip d = d := by
  simp [tree,h]

/-- An invariant of the walk is constant around every vertex. At most
one port is the parent port. Child edges use the induction hypothesis.
The other ports are fixed points. -/
theorem around {r : V → Bool} (hp : Valid G r p) (f : Dart V → ℕ)
    (h : ∀ d, f (face (tree G p) d) = f d) (v : V) (i j : Port) :
    f (v,i) = f (v,j) := by
  induction v using (measure (fun w => M - depth (p w))).wf.induction generalizing i j with
  | h v ih =>
    let a := (p v).2
    have at_other (k : Port) (hk : k ≠ a) : f (v,k+1) = f (v,k) := by
      let d := (v,k)
      have eq : f (rot ((tree G p).flip d)) = f d := h d
      by_cases ch : child G p v k
      · have hd : (tree G p).flip d = G.flip d := retained _ _ ch
        have ne := hp.child_lt _ _ ch
        have hb : depth (p (G.flip d).1) < M := (p _).1.isLt
        have lt : M - depth (p (G.flip d).1) < M - depth (p v) := by dsimp [d] at *; omega
        rw [hd] at eq
        have k' := h (G.flip d)
        rw [face_apply,← hd, flip_flip, hd] at k'
        exact k'.trans ((ih _ lt _ _).trans eq)
      · have keep : (tree G p).flip d = d := ite_eq_right (not_or.mpr ⟨fun t => hk t.2,ch⟩)
        rwa [keep] at eq
    have one (k : Port) : f (v,k) = f (v,a+1) := by
      have all (u : Port) : f (v,a+1+u) = f (v,a+1) := by
        refine cycle_induction (P := fun u : Port => f (v,a+1+u) = f (v,a+1)) (by simp) (fun z hz => ?_) u
        rw [←add_assoc (a+1) z 1]
        by_cases t : a+1+z = a
        · rw [t]
        exact (at_other _ t).trans hz
      simpa using all (k-(a+1))
    exact (one i).trans (one j).symm

theorem constant {r : V → Bool} (hp : Valid G r p) {v : V} (hr : ∀ x, r x = true → x = v)
    (f : Dart V → ℕ) (h : ∀ d, f (face (tree G p) d) = f d) (d : Dart V) :
    f d = f (v,0) := by
  have a := around G p hp f h
  have eq (w : V) : f (w,0) = f (v,0) := by
    refine hp.topDown (P := fun w => f (w,0) = f (v,0))
      (fun x hx => by rw [hr x hx]) ?_ w
    intro x i hi he
    have k := h (x,i)
    rw [face_apply,retained G p hi] at k
    exact (a _ _ _).trans (k.trans ((a _ _ _).trans he))
  exact (a _ _ _).trans (eq d.1)

/-- Enumerate a single cycle from s. Walk backwards to s to prove that
the first |D| forward iterates from s contain every point. -/
theorem aroundOnce {D : Type} [Fintype D] [Nonempty D] (π : Equiv.Perm D) (s : D)
    (hc : ∀ (f : D → ℕ), (∀ d, f (π d) = f d) → ∀ d, f d = f s) :
    ∃ t : Fin (Fintype.card D) ≃ D, ∀ i, t (i+1) = π (t i) := by
  let start (d : D) : ℕ := if d = s then 0 else 1
  let back (d : D) := [π.symm d]
  let n := Fintype.card D
  let run := Walk.run start back n
  let loss (d) := start (run d).1
  let len (d) := (run d).2
  have ok (d) : Walk.Correct start back n d := Walk.correct _ _ (Nat.card_eq_fintype_card).le d
  have hn (d) : loss (π d) ≤ loss d :=
    ((ok _).adj _ (List.mem_map_of_mem (show d ∈ back (π d) by simp [back]))).1
  have uniform := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hn i)).mp
    (Equiv.sum_comp π loss)
  have at_s : loss s = 0 := Nat.eq_zero_of_le_zero ((ok s).le.trans (by simp [start]))
  have low (d) : loss d = 0 := (hc loss (fun i => uniform i (Finset.mem_univ i)) d).trans at_s
  let a (i : Fin n) := π^[i.val] s
  have cover (d : D) : a ⟨len d,(ok d).short⟩ = d := by
    change π^[len d] s = d
    induction d using (measure len).wf.induction with
    | h d ih =>
      have value : start (run d).1 = 0 := low d
      by_cases h : d = s
      · have e : len d = 0 := (ok d).zero (value.trans (by simp [h,start]))
        rw [e,Function.iterate_zero_apply,h]
      obtain ⟨w,hw,_,eq⟩ := (ok d).closer (by simpa [start,h] using value)
      obtain rfl := List.mem_singleton.mp hw
      change len d = len (π.symm d) + 1 at eq
      rw [eq,Function.iterate_succ_apply',ih _ (Nat.lt_of_succ_le eq.ge),π.apply_symm_apply]
  have bij := (Fintype.bijective_iff_surjective_and_card a).mpr
    ⟨fun d => ⟨_,cover d⟩,Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective a bij,fun j => ?_⟩
  change a (j+1) = π (a j)
  rw [show a (j+1) = π^[((j.val+1)%n)] s by simp [a,n, Fin.add_def]]
  by_cases b : j.val+1 < n
  · rw [Nat.mod_eq_of_lt b, Function.iterate_succ_apply']
  have he : j.val+1 = n := by have h : j.val < n := j.isLt; omega
  rw [he,Nat.mod_self,Function.iterate_zero_apply]
  obtain ⟨⟨i,hi⟩,h⟩ := bij.2 (π (a j))
  cases i with
  | zero => exact h
  | succ i =>
    exfalso
    change π^[i+1] s = π (a j) at h
    rw [Function.iterate_succ_apply'] at h
    have eq : (⟨i,by omega⟩ : Fin n) = j := bij.1 (π.injective h)
    have e : i = j.val := congrArg Fin.val eq
    omega

variable {N : ℕ}

/-- The prefix sums of the prescribed port values give a single
potential on the tree tour. -/
def accumulate (N : ℕ) : (Fin N → ℚ) →ₗ[ℚ] (Fin N → ℚ) where
  toFun := partialSums
  map_add' x y := by
    cases N with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n =>
      funext i
      induction i using Fin.induction with
      | zero => simp [partialSums]
      | succ i ih =>
        simp [partialSums] at ih ⊢
        rw [ih];ring
  map_smul' a x := by
    cases N with
    | zero => exact funext fun i => Fin.elim0 i
    | succ n =>
      funext i
      induction i using Fin.induction with
      | zero => simp [partialSums]
      | succ i ih =>
        simp [partialSums] at ih ⊢
        rw [ih,mul_add]

variable (S : Dart V → Prop) (e : Fin N ≃ Dart V)

def masked (x : Dart V → ℚ) (d : Dart V) := if S d then x d else 0

def cum (x : Dart V → ℚ) (d : Dart V) := accumulate N (masked S x ∘ e) (e.symm d)

def wire (T : Map V) : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ) where
  toFun x d := masked S x d + (cum S e x (T.flip d) - cum S e x d)
  map_add' x y := by
    have sum : masked S (x+y) = masked S x + masked S y := by
      funext d; by_cases h : S d <;> simp [masked,h]
    funext d
    simp only [sum, cum, Pi.add_apply, show (masked S x + masked S y) ∘ e =
      (masked S x ∘ e) + (masked S y ∘ e) by rfl, map_add]
    ring
  map_smul' a x := by
    have scale : masked S (a • x) = a • masked S x := by
      funext d; by_cases h : S d <;> simp [masked,h]
    funext d
    simp only [scale, cum, Pi.smul_apply, show (a • masked S x) ∘ e =
      a • (masked S x ∘ e) by rfl, map_smul,smul_eq_mul,RingHom.id_apply]
    ring

def boundary := (List.ofFn e).filter (S ·)

theorem mem (d : Dart V) : d ∈ boundary S e ↔ S d := by
  simp [boundary,List.mem_ofFn,e.surjective d]

theorem mass {x : Dart V → ℚ} (hx : ((boundary S e).map x).sum = 0) :
    ∑ i, (masked S x ∘ e) i = 0 := by
  unfold boundary at hx
  rw [←sum_map_ite_filter,List.map_ofFn,List.sum_ofFn] at hx
  exact hx

variable [NeZero N] (hs : ∀ d, S d → G.flip d = d)
    (seq : ∀ i, e (i+1) = face (tree G p) (e i))

local notation "T" => tree G p
local notation "R" => wire S e T

include hs seq

theorem gradient {x : Dart V → ℚ} (hx : ((boundary S e).map x).sum = 0) :
    Net.deriv (cum S e x) = R x := by
  have eq (d : Dart V) : cum S e x (rot ((T).flip d)) - cum S e x d = masked S x d := by
    obtain ⟨i,rfl⟩ := e.surjective d
    rw [← face_apply, ← seq i]
    simp only [cum,e.symm_apply_apply]
    exact diff _ (mass S e hx) i
  funext d
  have old := eq ((T).flip d)
  rw [flip_flip] at old
  change cum S e x (rot d) - cum S e x d = masked S x d + (cum S e x _ - cum S e x d)
  rw [show masked S x ((T).flip d) = masked S x d by
    by_cases h : S d
    · rw [fixed G p (hs _ h)]
    have hn : ¬ S ((T).flip d) := fun k => h (by rwa [←show d = (T).flip d by
      exact ((T).flip_flip d).symm.trans (fixed G p (hs _ k))] at k)
    simp [masked,h,hn]] at old
  rw [←old]; ring

theorem flow (x : Dart V → ℚ) (hx : ((boundary S e).map x).sum = 0) :
    G.Flow (boundary S e) (R x) := by
  constructor
  · intro v
    rw [← gradient G p S e hs seq hx]
    unfold Net.deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun i => cum S e x (v,i))
  · intro d hd
    have h := mt (mem S e d).mpr hd
    have hf : ¬S (G.flip d) := fun k => h (by rwa [←show d = G.flip d from
      (G.flip_flip d).symm.trans (hs _ k)] at k)
    have eq : ((T).flip d = G.flip d ∧ (T).flip (G.flip d) = d) ∨
        ((T).flip d = d ∧ (T).flip (G.flip d) = G.flip d) := by
      simp only [tree,flip_flip]
      split_ifs <;> tauto
    change masked S x (G.flip d) + (cum S e x ((T).flip (G.flip d)) - cum S e x (G.flip d)) =
      -(masked S x d + (cum S e x ((T).flip d) - cum S e x d))
    rcases eq with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,masked,h,hf]

/-- Across a tree edge the two endpoint contributions cancel. Elsewhere
the tour has exactly the prescribed increments, including zero increments. -/
theorem area_ok [Fintype V] (x y : Dart V → ℚ)
    (hx : ((boundary S e).map x).sum = 0) (hy : ((boundary S e).map y).sum = 0) :
    totalArea (pair (R x) (R y)) = area ((boundary S e).map (pair x y)) := by
  let A d := (2*cum S e x d + R x d)*R y d
  let B d := (2*cum S e x d + masked S x d)*masked S y d
  have skew (d : Dart V) : (A-B) ((T).flip d) = -(A-B) d := by
    by_cases hf : (T).flip d = d
    · simp [A,B,wire,hf]
    have h : ¬S d := fun t => hf (fixed G p (hs _ t))
    have h' : ¬S ((T).flip d) := fun t => hf
      (((T).flip_flip d).symm.trans (fixed G p (hs _ t))).symm
    simp [A,B,wire,masked,h,h',flip_flip]
    ring
  have eq : ∑ d,A d = ∑ d,B d := by
    have h := Equiv.sum_comp (T).involutive.toPerm (A-B)
    change (∑ d,(A-B) ((T).flip d)) = _ at h
    simp only [skew,Finset.sum_neg_distrib] at h
    rw [←sub_eq_zero, ←Finset.sum_sub_distrib]
    exact neg_eq_self.mp h
  have top := Net.totalFormula _ _ _ (gradient G p S e hs seq hx) (flow G p S e hs seq y hy)
  change totalArea (pair (R x) (R y)) = ∑ d, A d at top
  rw [top,eq, ← Equiv.sum_comp e B]
  have bot := area_formula (masked S x ∘ e) (masked S y ∘ e)
    (partialSums (masked S x ∘ e)) (diff _ (mass S e hx)) (mass S e hy)
  have scaled (i) : (masked S x (e i),masked S y (e i)) =
      if S (e i) then pair x y (e i) else 0 := by
    by_cases h : S (e i) <;> simp [pair,masked,h]
  unfold boundary
  rw [←area_map_ite_filter,List.map_ofFn]
  simpa only [B,cum,e.symm_apply_apply,Function.comp_apply,scaled] using! bot.symm

end Tour

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map

/-- One boundary order and one linear map for both applications. -/
theorem HasOpenLift.treeStep {V : Type} {G : Map V} [Finite V] (conn : G.Preconn)
    (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ S d) ∧ Nonempty (G.OpenLift l) := by
  classical
  let := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl empty =>
    refine ⟨[],by simp,fun d => isEmptyElim d.1,⟨0,by simp,?_,?_⟩⟩
    · exact fun _ _ => ⟨fun v => isEmptyElim v,fun d => isEmptyElim d.1⟩
    · intros; simp [totalArea_eq]
  | inr live =>
    obtain ⟨v⟩ := live
    let : Nonempty V := ⟨v⟩
    let r (w : V) := decide (w = v)
    have hr : ∃! w, r w = true := ⟨v,by simp [r],by simp [r]⟩
    obtain ⟨p,hp⟩ := Separator.Parent.exists_valid (M:=Nat.card V) le_rfl conn hr
    obtain ⟨e,seq⟩ := Tour.aroundOnce (Euler.face (Tour.tree G p)) (v,0)
      (Tour.constant G p hp (fun w h => by simpa [r] using h))
    refine ⟨Tour.boundary S e,(List.nodup_ofFn.mpr e.injective).filter _,
      Tour.mem S e,⟨Tour.wire S e (Tour.tree G p),?_,Tour.flow G p S e fixed seq,
      Tour.area_ok G p S e fixed seq⟩⟩
    intro x d hd
    have h := (Tour.mem S e d).mp hd
    simp [Tour.wire,Tour.masked,h,Tour.fixed G p (fixed _ h)]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def Skew (x : I → I → ℚ) : Prop := ∀ i j, x j i = -(x i j)
def Balanced (l : I → List I) (x : I → I → ℚ) : Prop :=
  ∀ i, ((l i).map (x i)).sum = 0

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

private theorem least_dart [Finite V] (G : Map V) (p : V → I) (s : Finset I) :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1, p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i, j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  classical
  let := Fintype.ofFinite (Dart V)

  let f := Fintype.equivFin (Dart V)
  let cost (d : Dart V) := min (f d) (f (G.flip d))
  have sym d : cost (G.flip d) = cost d := by simp [cost, min_comm]
  have direct (d e : Dart V) (he : cost d = cost e) : e = d ∨ e = G.flip d := by
    unfold cost at he
    rcases le_total (f d) (f (G.flip d)) with hd | hd <;>
      rcases le_total (f e) (f (G.flip e)) with hf | hf
    · rw [min_eq_left hd, min_eq_left hf] at he
      exact .inl (f.injective he.symm)
    · rw [min_eq_left hd, min_eq_right hf] at he
      exact .inr (by rw [f.injective he, G.flip_flip])
    · rw [min_eq_right hd, min_eq_left hf] at he
      exact .inr (f.injective he.symm)
    · rw [min_eq_right hd, min_eq_right hf] at he
      exact .inl (G.involutive.injective (f.injective he.symm))
  have oriented {d e : Dart V} (a : p e.1 = p d.1)
      (nne : p d.1 ≠ p (G.flip d).1)
      (he : cost d = cost e) : e = d :=
    (direct d e he).resolve_right fun h => nne (a.symm.trans (congrArg (fun q => p q.1) h))
  let src (d : Dart V) := p d.1
  let tgt (d : Dart V) := src (G.flip d)
  refine ⟨fun d => (src d,tgt d) ∈ G.arcs p s ∧
    ∀ e, src e = src d → tgt e = tgt d → cost d ≤ cost e,
    fun _ h => h.1, ?_, ?_⟩
  · rintro d ⟨ha,hm⟩
    constructor
    · obtain ⟨i,j,n,_⟩ := (mem_arcs ..).mp ha
      rw [show tgt (G.flip d) = src d by simp [tgt]]
      exact (mem_arcs ..).mpr ⟨j,i,n.symm,G.flip d,rfl,by simp [src]⟩
    · intro e h₁ h₂
      rw [sym, ← sym e]
      exact hm _ (by simpa [tgt] using h₂) (by simpa [tgt] using h₁)
  · intro i j hij
    obtain ⟨_,_,nne,h⟩ := (mem_arcs ..).mp hij
    change i ≠ j at nne
    obtain ⟨d,hd,hm⟩ :=
      (Finset.univ.filter (fun d => src d = i ∧ tgt d = j)).exists_min_image cost
        (by simpa [Finset.Nonempty, src, tgt] using h)
    obtain ⟨_,rfl,rfl⟩ := Finset.mem_filter.mp hd

    have hm' e (a : src e = src d) (b : tgt e = tgt d) :=
      hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩)
    refine ⟨d, ⟨⟨hij,hm'⟩,rfl,rfl⟩, ?_⟩
    rintro e ⟨⟨_,he⟩,a,b⟩
    exact oriented a nne (le_antisymm (hm' _ a b) (he _ a.symm b.symm))

theorem contraction [Finite V] [Fintype I] {G : Map V} {k : ℕ} (hg : G.Limited k)
    (p : V → I) (hp : G.Part p) (s : Finset I) :
    ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨use,hu,hflip,he⟩ := least_dart G p s
  let W i := {v // p v = i}
  let H i : Map (W i) := G.induce (p · = i)
  let emb (i) : Dart (W i) → Dart V := onDart Subtype.val
  let tgt (i) (d : Dart (W i)) := p (G.flip (emb i d)).1
  have src (i) (d) : p (emb i d).1 = i := d.1.property
  have arc (i d) (hd : use (emb i d)) : (i, tgt i d) ∈ G.arcs p s := by
    have := hu _ hd
    rwa [src] at this
  have ne (i d) (hd : use (emb i d)) : tgt i d ≠ i :=
    ((mem_arcs ..).mp (arc _ _ hd)).2.2.1.symm
  have fixed (i d) (nd : tgt i d ≠ i) : (H i).flip d = d :=
    G.induce_flip_of_neg _ _ nd
  choose b nod mem routing using fun i =>
    HasOpenLift.treeStep (hp i) (fun d => use (emb i d)) (fun d hd => fixed i d (ne i d hd))

  let l i := (b i).map (tgt i)
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    apply (nod i).map_on
    intro d hd e he' eq
    have de := (mem i d).mp hd
    have same := (he _ _ (arc i d de)).unique
      (show use (emb i d) ∧ _ from ⟨de,src i d,rfl⟩)
      (show use (emb i e) ∧ _ from ⟨(mem i e).mp he',src i e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart V => d.2) same)
  · intro i j
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact arc _ _ ((mem _ _).mp hd)
    · intro h
      obtain ⟨d,⟨hd,eq,eq'⟩,_⟩ := he i j h
      exact List.mem_map.mpr ⟨(⟨d.1,eq⟩, d.2), (mem _ _).mpr hd, eq'⟩
  let r (i) : (H i).OpenLift (b i) := (routing i).some
  let inpt (i) (x : I → I → ℚ) (d) := x i (tgt i d)
  let piece (i) : (I → I → ℚ) →ₗ[ℚ] Dart (W i) → ℚ := {
    toFun := fun x => (r i).route (inpt i x)
    map_add' := fun x y => (r i).route.map_add (inpt i x) (inpt i y)
    map_smul' := fun c x => (r i).route.map_smul c (inpt i x)
  }

  let mk (d : Dart V) : Dart (W (p d.1)) := (⟨_,rfl⟩,d.2)
  let liftX : (I → I → ℚ) →ₗ[ℚ] Dart V → ℚ := {
    toFun := fun x d => piece _ x (mk d)
    map_add' := fun x y => funext fun d => congrFun ((piece _).map_add x y) (mk d)
    map_smul' := fun c x => funext fun d => congrFun ((piece _).map_smul c x) (mk d)
  }
  have restrict x i d : liftX x (emb i d) = piece i x d := by
    obtain ⟨⟨v,hv⟩,q⟩ := d
    subst i
    rfl
  have bal (x) (hx : Balanced l x) (i) : ((b i).map (inpt i x)).sum = 0 := by
    simpa only [l,List.map_map,Function.comp_def,inpt] using hx i
  have flow (x) (sk : Skew x) (hx : Balanced l x) : G.Flow [] (liftX x) := by
    have localFlow i : (H i).Flow (b i) (piece i x) := (r i).flow _ (bal _ hx _)
    have value d (hd : use d) : liftX x d = x (p d.1) (p (G.flip d).1) :=
      (r _).agree (inpt _ x) (mk d) ((mem _ _).mpr hd)
    have zer d (hd : ¬use d) (cut : p (G.flip d).1 ≠ p d.1) : liftX x d = 0 :=
      (localFlow _).zero (mk d) (mt (mem _ _).mp hd) (fixed _ _ cut)

    constructor
    · exact fun v => (localFlow _).sum ⟨v,rfl⟩
    · intro d _
      by_cases hd : use d
      · rw [value _ (hflip d hd), value d hd, flip_flip]
        exact sk _ _
      by_cases cut : p (G.flip d).1 ≠ p d.1
      · have hf : ¬use (G.flip d) := fun h => hd (by simpa using hflip _ h)
        rw [zer _ hf (by simpa using cut.symm), zer _ hd cut, neg_zero]
      have eq : emb _ ((H _).flip (mk d)) = G.flip d := by
        unfold H
        rw [G.induce_flip_of_pos _ _ (not_not.mp cut)]
      rw [← eq, restrict]
      exact (localFlow _).neg (mk d) (mt (mem _ _).mp hd)
  obtain ⟨test,htest⟩ := hg
  refine ⟨test.comp liftX, ?_⟩
  intro x y sx sy hx hy ker
  rw [← htest _ ((flow x sx hx).pair (flow y sy hy)) ker, totalArea_eq,
    ← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (piece i x) (piece i y)) := by
      rw [show l i = (b i).map (tgt i) from rfl, List.map_map]
      exact ((r i).area_eq _ _ (bal _ hx i) (bal _ hy i)).symm
    _ = totalArea ((pair (liftX x) (liftX y)) ∘ emb i) := by
      congr 1
      funext d
      simp [pair,restrict]
    _ = _ := totalArea_eq _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

At each vertex read the prefix sums c of the outgoing x values. Test
balance of x and of the antisymmetric part y of 2c+x. If the old tests
also vanish, the total area for (x,y) is zero, but it is half the sum
of the squares of y. Thus 2c+x is symmetric. On this kernel each
prefix is a linear form. Every nonzero form occurs on at least three
directed edges. The distinct nonzero forms determine the entire flow,
since x is the difference between opposite prefixes.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

open Finset
open scoped Classical
variable {I : Type}

private def before (l : List I) (j : I) : (I → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ((l.takeWhile (fun i => decide (i ≠ j))).map x).sum
  map_add' _ _ := List.sum_map_add
  map_smul' _ _ := List.sum_map_mul_left ..

private theorem head (i : I) (l : List I) (x : I → ℚ) : before (i::l) i x = 0 := by
  simp [before]

private theorem more {i j : I} (h : i ≠ j) (l : List I) (x : I → ℚ) :
    before (i::l) j x = x i + before l j x := by
  simp [before,h]

private theorem prev {l : List I} (hl : l.Nodup) {j : I} (hj : j ∈ l) :
    (∀ x, before l j x = 0) ∨
      ∃ k ∈ l, k ≠ j ∧ ∀ x, before l j x = before l k x + x k := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hj with rfl|hj
    · exact .inl (head _ _)
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    right
    rcases ih hn hj with h|⟨k,hk,d,t⟩
    · exact ⟨i,List.mem_cons_self,ne,fun x => by rw [more ne,head,h,zero_add,add_zero]⟩
    have a : i ≠ k := fun e => hi (e.symm ▸ hk)
    exact ⟨k,List.mem_cons_of_mem _ hk,d,fun x => by rw [more ne,more a,t,add_assoc]⟩

private theorem front {l : List I} (h : l.Nodup) (x y : I → ℚ) :
    area (l.map (pair x y)) + (l.map x).sum*(l.map y).sum =
      (l.map fun j => (2*before l j x+x j)*y j).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have eq : (l.map fun j => (2*before (i::l) j x+x j)*y j) =
        l.map fun j => 2*x i*y j+(2*before l j x+x j)*y j := by
      apply List.map_congr_left
      intro j hj
      have ne : i ≠ j := fun e => a (e.symm ▸ hj)
      rw [more ne];ring
    simp only [List.map_cons, List.sum_cons, area_cons, eq, head, wedge, list_sum_pair,
      List.sum_map_add,List.sum_map_mul_left, ← ih b]
    simp
    ring

variable [Fintype I] {A : Finset (I × I)} {l : I → List I} {k : ℕ}

private theorem restore (nod : ∀ i, (l i).Nodup) (mem : ∀ i j, j ∈ l i ↔ (i,j) ∈ A)
    (rev : ∀ d ∈ A, d.swap ∈ A) (x : I → I → ℚ) (hx : Skew x) (bx : Balanced l x)
    (w : I → I → ℚ) (hw : ∀ i j, w i j = 2 * before (l i) j (x i) + x i j)
    (y : I → I → ℚ) (hy : ∀ i j, y i j = w i j - w j i)
    (hz : ∑ i, area ((l i).map (pair (x i) (y i))) = 0) :
    ∀ i j, j ∈ l i → before (l i) j (x i) + x i j = before (l j) i (x j) := by
  let f (d : I × I) := w d.1 d.2 * y d.1 d.2
  have zero : ∑ d ∈ A, f d = 0 := by
    rw [← hz, show ∑ d ∈ A, f d = ∑ d : I × I, if d ∈ A then f d else 0 by simp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, show univ.filter (fun j => (i,j) ∈ A) = (l i).toFinset by
      ext; simp [mem], List.sum_toFinset _ (nod i)]
    simpa only [bx i,zero_mul,add_zero,f,hw] using (front (nod i) (x i) (y i)).symm
  have revzero : ∑ d ∈ A, f d.swap = 0 := by
    rw [← zero]
    exact sum_bij (fun d _ => d.swap) rev (fun _ _ _ _ h => Prod.swap_injective h)
      (fun d hd => ⟨d.swap,rev _ hd,Prod.swap_swap d⟩) (fun _ _ => rfl)
  have sq : ∑ d ∈ A, (y d.1 d.2)^2 = 0 := by
    rw [←zero, ←add_zero (∑ d ∈ A, f d), ← revzero, ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [f,Prod.swap,hy];ring
  intro i j hij
  have a := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp sq
    (i,j) ((mem i j).mp hij))
  change y i j = 0 at a
  rw [hy,hw,hw,hx i j] at a
  linarith

/- Walk back twice from the occurrence of a nonzero prefix.
The heads are distinct because there are no loops or repeated neighbors. -/
omit [Fintype I] in
private theorem three_arcs {F : Type} [Zero F] (loop : ∀ i, i ∉ l i)
    (mem : ∀ i j, j ∈ l i ↔ (i,j) ∈ A) (c : I × I → F)
    (back : ∀ i j, j ∈ l i → c (i,j) ≠ 0 →
      ∃ u, i ∈ l u ∧ u ≠ j ∧ c (u,i) = c (i,j))
    {f : F} (hf : f ∈ (A.image c).erase 0) :
    3 ≤ #{d ∈ A | c d = f} := by
  obtain ⟨nz,hm⟩ := mem_erase.mp hf
  obtain ⟨⟨i,j⟩,m,rfl⟩ := mem_image.mp hm
  obtain ⟨u,h,d,a⟩ := back i j ((mem i j).mpr m) nz
  obtain ⟨v,hv,_,b⟩ := back u i h (a ▸ nz)
  have ne : i ≠ j := fun e => loop i (e.symm ▸ (mem i j).mpr m)
  have nu : u ≠ i := fun e => loop u (e.symm ▸ h)
  calc
    3 = #({(i,j),(u,i),(v,u)} : Finset (I × I)) := by
      simp [ne.symm,nu.symm,d.symm]
    _ ≤ _ := by
      apply card_le_card
      simp [Finset.subset_iff,m,(mem u i).mp h,(mem v u).mp hv,a,b]

/- The distinct nonzero coordinate forms suffice to recover a vector.
If each occurs three times, the dimension is at most one third of the
number of coordinates. -/
omit [Fintype I] in
private theorem rank_third {D : Type} [AddCommGroup D] [Module ℚ D]
    (c : I × I → D →ₗ[ℚ] ℚ)
    (three : ∀ f ∈ (A.image c).erase 0, 3 ≤ #{d ∈ A | c d = f})
    (recover : ∀ v, (∀ d ∈ A, c d v = 0) → v = 0) :
    3 * Module.finrank ℚ D ≤ A.card := by
  let C := (A.image c).erase 0
  let E : D →ₗ[ℚ] (↥C → ℚ) := LinearMap.pi fun f => f.val
  have inj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr fun v hv => recover v ?_
    intro d hd
    by_cases z : c d = 0
    · simp [z]
    exact congrFun hv ⟨c d,mem_erase.mpr ⟨z,mem_image_of_mem c hd⟩⟩
  have h : Module.finrank ℚ D ≤ C.card := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  calc
    _ ≤ 3 * C.card := Nat.mul_le_mul_left _ h
    _ = ∑ _ ∈ C, 3 := by simp [mul_comm]
    _ ≤ ∑ f ∈ C, #{d ∈ A | c d = f} := sum_le_sum three
    _ ≤ _ := (sum_card_fiberwise_eq_card_filter A C c).le.trans (card_filter_le ..)

private def checks (s : Finset I) (l : I → List I) :
    (I → I → ℚ) →ₗ[ℚ] (↥s → ℚ) where
  toFun x i := ((l i).map (x i)).sum
  map_add' _ _ := funext fun _ => List.sum_map_add
  map_smul' _ _ := funext fun _ => List.sum_map_mul_left ..

omit [Fintype I] in
private theorem extract (s : Finset I) (off : ∀ i ∉ s, l i = [])
    {x : I → I → ℚ} (h : checks s l x = 0) : Balanced l x := by
  intro i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i,hi⟩
  · simp [off i hi]

theorem pair_bound (s : Finset I) (nod : ∀ i, (l i).Nodup)
    (loop : ∀ i, i ∉ l i) (off : ∀ i ∉ s, l i = []) (low : LowRank l k)
    (mem : ∀ i j, j ∈ l i ↔ (i,j) ∈ A) (rev : ∀ d ∈ A, d.swap ∈ A) :
    A.card ≤ 12*s.card + 6*k := by
  obtain ⟨test,ht⟩ := low
  let h (i : I) : ℚ := ((Fintype.equivFin I i).val : ℚ)
  have hc : Function.Injective h := fun i j e =>
    (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (R := ℚ) e))
  let edge (d : I × I) := h d.1 < h d.2
  let H := A.filter edge
  have order (d : I × I) (hd : d ∈ A) : edge d.swap ↔ ¬ edge d := by
    have ne : d.1 ≠ d.2 := fun e => loop d.1 (e.symm ▸ (mem d.1 d.2).mpr hd)
    exact (lt_iff_le_and_ne.trans (and_iff_left (hc.ne ne.symm))).trans not_lt.symm
  have count : 2 * H.card = A.card := by
    rw [two_mul]
    have eq : H.card = (A.filter (fun d => ¬edge d)).card := by
      refine card_bij (fun d _ => d.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro d hd
        obtain ⟨a,b⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨rev _ a,fun j => (order d a).mp j b⟩
      · intro d hd
        obtain ⟨a,b⟩ := mem_filter.mp hd
        exact ⟨d.swap,mem_filter.mpr ⟨rev _ a,(order d a).mpr b⟩,Prod.swap_swap d⟩
    exact (congrArg (H.card + ·) eq).trans (card_filter_add_card_filter_not ..)
  let D := ↥H → ℚ
  let u (i j : I) : D →ₗ[ℚ] ℚ :=
    if d : (i,j) ∈ H then LinearMap.proj ⟨(i,j),d⟩ else 0
  let x i j := u i j - u j i
  let X := LinearMap.pi fun i => LinearMap.pi (x i)
  let p i j := (before (l i) j).comp (LinearMap.pi (x i))
  let w i j := (2:ℚ) • p i j + x i j
  let Y := LinearMap.pi fun i => LinearMap.pi fun j => w i j - w j i
  let T := ((checks s l).comp X).prod (((checks s l).comp Y).prod (test.comp X))
  let c := fun d : I × I => (p d.1 d.2).domRestrict (LinearMap.ker T)
  have step (v : LinearMap.ker T) : ∀ i j, j ∈ l i → c (i,j) v + x i j v.val = c (j,i) v := by
    have t : (checks s l (X v.val), checks s l (Y v.val), test (X v.val)) = (0,0,0) := v.property
    simp only [Prod.mk.injEq] at t
    have bx := extract s off t.1
    have sk : Skew (X v.val) := fun _ _ => (neg_sub ..).symm
    exact restore nod mem rev (X v.val) sk bx (fun i j => w i j v.val) (fun _ _ => rfl)
      (Y v.val) (fun _ _ => rfl)
      (ht _ _ sk (fun _ _ => (neg_sub ..).symm) bx (extract s off t.2.1) t.2.2)
  have back i j (a : j ∈ l i) (nz : c (i,j) ≠ 0) :
      ∃ u, i ∈ l u ∧ u ≠ j ∧ c (u,i) = c (i,j) := by
    rcases prev (nod i) a with e|⟨u,hu,d,b⟩
    · exact (nz (LinearMap.ext fun v => e (X v.val i))).elim
    refine ⟨u,(mem u i).mpr (rev _ ((mem i u).mp hu)),d,LinearMap.ext fun v => ?_⟩
    exact (step v i u hu).symm.trans (b (X v.val i)).symm
  have rank := rank_third c (fun _ => three_arcs loop mem c back) (by
    intro v hv
    apply Subtype.ext
    funext ⟨⟨i,j⟩,m⟩
    have g := (mem_filter.mp m).1
    have nm : (j,i) ∉ H := fun t => (order _ g).mp (mem_filter.mp t).2 (mem_filter.mp m).2
    have q := step v i j ((mem i j).mpr g)
    rw [hv _ g,hv (j,i) (rev _ g),zero_add] at q
    simpa only [x,u,dite_eq_left m,dite_eq_right nm,sub_zero] using! q)
  have total : Module.finrank ℚ (LinearMap.range T) + Module.finrank ℚ (LinearMap.ker T) =
      H.card := T.finrank_range_add_finrank_ker.trans (by simp [D])
  have paid : Module.finrank ℚ (LinearMap.range T) ≤ s.card + (s.card + k) := by
    simpa [Module.finrank_prod] using (LinearMap.range T).finrank_le
  omega

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Finset Map

theorem SparseGenus.pairStep {V : Type} [Finite V] {G : Map V} {k : ℕ}
    (hg : G.Limited k) : G.Sparse k := by
  intro I _ p hp s
  classical
  let := Fintype.ofFinite I
  obtain ⟨l,nod,mem,low⟩ := Minor.contraction hg p hp s
  have loop i : i ∉ l i := by simp [mem]
  have off i (hi : i ∉ s) : l i = [] := by
    simp [List.eq_nil_iff_forall_not_mem, mem, hi]
  have rev : ∀ d ∈ G.arcs p s, d.swap ∈ G.arcs p s := by
    intro d h
    obtain ⟨a,b,c,u,f,g⟩ := (mem_arcs ..).mp h
    exact (mem_arcs ..).mpr ⟨b,a,c.symm,G.flip u,g,by rw [G.flip_flip]; exact f⟩
  exact (Minor.pair_bound s nod loop off low mem rev).trans (by omega)

theorem Map.Panel.sparse {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.pairStep h.limited

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
