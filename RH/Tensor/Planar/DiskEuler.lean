module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Diagonal.Walk
public import RH.Tensor.Separation.SeparatorTree
public import RH.Tensor.Planar.DiskBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Euler certificate of the disk identity

Read a flow from one coordinate for every edge or terminal. The
vertex sums are independent equations since any vertex can send a
unit flow to a terminal. Differences of face potentials satisfy them
all, and the only ambiguity is a constant. The Euler count asks exactly
whether every flow arises this way. In that case the face order gives
the disk identity. Conversely, the area identity recovers the potentials
and forces their cyclic order on the terminals.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

def partialSums (x : Fin n → ℚ) : Fin n → ℚ :=
  match n, x with
  | 0, _ => Fin.elim0
  | _+1, x => Fin.induction 0 fun i t => t + x i.castSucc

theorem diff [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∀ i, partialSums x (i+1) - partialSums x i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c := partialSums x
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, partialSums, Fin.coeSucc_eq_succ]
  refine Fin.lastCases ?_ aux
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this

private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

/-- The edge table only requires opposite values on paired ports. When
all four entries at each vertex sum to zero it is a flow. -/
def Paired (x : Dart V → ℚ) := ∀ d ∉ n.boundary, x (n.g.flip d) = -x d

/-- Read the sum of the four port values at each vertex. -/
def vertexSum : (Dart V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ i, x (v,i)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

def Matches (c : Dart V → ℚ) := ∀ d ∉ n.boundary, c (face n.g d) = c d

theorem cross {c : Dart V → ℚ} (hc : n.Matches c) {d : Dart V} (hd : d ∉ n.boundary) :
    c (rot d) = c (n.g.flip d) := by
  simpa [face_apply] using hc _ (n.other hd)

theorem flow_deriv {c : Dart V → ℚ} (hc : n.Matches c) : n.g.Flow n.boundary (deriv c) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c (v,p))
  · intro d hd
    have h : c (rot (n.g.flip d)) = c d := hc d hd
    simp [deriv, h, n.cross hc hd]

def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

private theorem vertexSum_single (d : Dart V) (v : V) :
    vertexSum (single d) v = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [vertexSum, single, h]

private theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

private theorem end_pair (i : Fin b) : n.Paired (single (n.t i)) := by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]

private theorem edge_pair (d : Dart V) : n.Paired (single d - single (n.g.flip d)) := by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl

section Sends
variable [NeZero b]

open Separator.Parent

/-- A unit sent from v along the recorded parent ports exits at terminal
zero. The vertex sums are one at v and zero everywhere else. -/
def route {M : ℕ} (p : V → Label M) : ℕ → V → Dart V → ℚ
  | 0, _ => single (n.t 0)
  | k+1, v => if depth (p v) = 0 then single (n.t 0) else
      let d := (v,(p v).2)
      single d - single (n.g.flip d) + route p k (n.g.flip d).1

structure Routes (z : V → Dart V → ℚ) : Prop where
  pair (v : V) : n.Paired (z v)
  unit (v w : V) : vertexSum (z v) w = single v w

theorem routes {M : ℕ} {p : V → Label M} {root : V → Bool}
    (valid : Valid n.g root p) (hr : ∀ v, root v = true → v = (n.t 0).1) :
    n.Routes (n.route p M) := by
  have go (k : ℕ) (v : V) (h : depth (p v) < k) :
      n.Paired (n.route p k v) ∧ ∀ w, vertexSum (n.route p k v) w = single v w := by
    induction k generalizing v with
    | zero => omega
    | succ k ih =>
      rw [route]
      split
      · next hv =>
        rw [hr v ((valid.root_iff v).mpr hv)]
        exact ⟨n.end_pair 0,vertexSum_single _⟩
      · next hv =>
        let d := (v,(p v).2)
        obtain ⟨a,j⟩ := ih _ ((valid.send_lt d ⟨hv,rfl⟩).trans_le (Nat.le_of_lt_succ h))
        refine ⟨fun e he => ?_,fun w => ?_⟩
        · exact ((congrArg₂ (· + ·) (n.edge_pair d e he) (a e he)).trans (neg_add ..).symm)
        · change vertexSum (single d - single (n.g.flip d) + n.route p k (n.g.flip d).1) w = single d.1 w
          simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply]
          rw [vertexSum_single, vertexSum_single, j,sub_add_cancel]
  exact ⟨fun v => (go _ v (p v).1.isLt).1, fun v => (go _ v (p v).1.isLt).2⟩

end Sends

section Area

variable [Fintype V]

theorem totalFormula {G : Map V} {l : List (Dart V)} (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : G.Flow l y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : (Dart V → ℚ) →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y d - ∑ i, w i * y (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

variable [NeZero b]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

/-- Subtract the selected root paths from test vectors. This tests
the area on genuine flows and fixes all additive constants at once. -/
theorem integrate {z : V → Dart V → ℚ} (hz : n.Routes z)
    (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c, n.Matches c ∧ deriv c = x ∧ c (n.t 0) = r ∧ n.Follows c := by
  let c (d : Dart V) := partialSums (fun i => x (d.1,i)) d.2
  have hc' (d : Dart V) : c (rot d) - c d = x d := diff _ (hx.sum d.1) d.2
  let g := partialSums (fun i => x (n.t i))
  have hg := diff _ (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*g i + x (n.t i)
  let s v := n.discrepancy a w (z v)
  have hd (y : Dart V → ℚ) (hy : n.g.Flow n.boundary y) : n.discrepancy a w y = 0 := by
    exact sub_eq_zero.mpr <| (totalFormula _ _ _ (funext hc') hy).symm.trans <|
      (h _ (hx.pair hy)).trans (n.outerFormula _ _ _ hg hy)

  have hs (i : Fin b) : a (n.t i) - w i = s (n.t i).1 := by
    have h₀ := hd (single (n.t i) - z (n.t i).1) ⟨fun v => show vertexSum _ _ = 0 by
      rw [map_sub,Pi.sub_apply,vertexSum_single,hz.unit,sub_self],
      fun d e => by simp [n.end_pair i d e, hz.pair _ d e, neg_sub]; ring⟩
    rw [map_sub,sub_eq_zero] at h₀
    have q (j : Fin b) : single (n.t i) (n.t j) = single i j := by simp [single,n.inj.eq_iff]
    simpa [s,discrepancy,q,dot_single] using h₀
  have he (d : Dart V) : a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1 := by
    have h₀ := hd (single d - single (n.g.flip d) - (z d.1 - z (n.g.flip d).1))
      ⟨fun v => show vertexSum _ _ = 0 by simp [vertexSum_single,hz.unit],
        fun e he => by rw [Pi.sub_apply,n.edge_pair d e he]; simp only [Pi.sub_apply,hz.pair _ e he]; ring⟩
    have q (j : Fin b) : (single d - single (n.g.flip d)) (n.t j) = 0 := by
      have k : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
      simp [single,k]; split <;> simp
    rw [map_sub,sub_eq_zero,map_sub (n.discrepancy a w) (z _)] at h₀
    unfold s
    rw [← h₀]
    simp only [discrepancy,LinearMap.coe_mk,AddHom.coe_mk,q,mul_zero,Finset.sum_const_zero,
      sub_zero,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,dot_single]
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-g 0)
  have mem : n.Matches c' := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = g i + (r-g 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨c',mem, funext gradient, ?_, ?_⟩
  · rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hg i

theorem integrated_area {c : Dart V → ℚ} (hc : n.Matches c) (hf : n.Follows c)
    (x y : Dart V → ℚ) (hx : deriv c = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c d + deriv c d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c (rot (n.g.flip d)) = c d := hc d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross hc hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

end Area

end Net
/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- The face test uses the same shortest-walk rule. The terminal label
is read at the representative and kept equal across each uncut step. -/
def Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop :=
  let w := if mark = none then l' else l
  Walk.Check key.val l.1.val l.2.1.val [(w.1.val,w.2.1.val)] ∧
  (l.1 = key → l.2.2 = mark) ∧ (mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2)

include r in theorem finite : _root_.Finite D := Finite.of_injective _ r.inj

def step (d : D) := if r.mark d = none then r.perm d else d

def follow (d : D) := [r.step d]
def priorityOf (d : D) := (r.key d).val
def walk := Walk.run r.priorityOf r.follow M
def root (d : D) := (r.walk d).1

theorem ok (d : D) : Walk.Correct r.priorityOf r.follow M d := by
  have := r.finite
  exact Walk.correct _ _ (by simpa using Nat.card_le_card_of_injective _ r.inj) d

theorem closer (d : D) (hd : r.root d ≠ d) :
    r.root (r.step d) = r.root d ∧ (r.walk d).2 = (r.walk (r.step d)).2 + 1 := by
  obtain ⟨z,hz,e,t⟩ := (r.ok d).closer (fun h => hd (r.inj (Fin.ext h)))
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  obtain rfl : x = r.step d := List.mem_singleton.mp hx
  exact ⟨r.inj (Fin.ext e.symm), t⟩

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  by_contra h
  have e := (r.closer d h).2
  rw [show r.step d = d by simp [step,hd]] at e
  omega

/-- At a nonterminal the next winner has no smaller key. A strict rise
at an unmarked winner cannot occur: the set above that key contains no
marked point and is closed under the permutation. -/
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  have le (e : D) (he : r.mark e = none) : r.key (r.root e) ≤ r.key (r.root (r.perm e)) :=
    ((r.ok e).adj _ (List.mem_map_of_mem (show r.perm e ∈ r.follow e by simp [follow,step,he]))).1
  by_cases h : r.root d = d
  swap
  · simpa [step,hd] using (r.closer d h).1
  apply r.inj
  refine le_antisymm ?_ (le d hd)
  rw [h]
  by_contra! lt
  have := r.finite
  let := Fintype.ofFinite D
  let bad (e : D) := if r.key d < r.key (r.root e) then 1 else 0
  have rise : ∑ e, bad e < ∑ e, bad (r.perm e) := by
    refine Finset.sum_lt_sum ?_ ⟨d, Finset.mem_univ _, by simp [bad,h,lt]⟩
    intro e _
    by_cases he : r.mark e = none
    · unfold bad
      split
      · next t => exact le_of_eq (ite_eq_left (t.trans_le (le e he))).symm
      · exact Nat.zero_le _
    · simp [bad,r.root_stop e he,not_lt.mpr (r.priority e d he hd)]
  exact rise.ne (Equiv.sum_comp r.perm bad).symm

theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  induction d using (measure (fun e => (r.walk e).2)).wf.induction with
  | h d ih =>
    by_cases e : r.root d = d
    · rw [e]
    obtain ⟨h,t⟩ := r.closer d e
    rw [← h,ih _ (Nat.lt_of_succ_le t.symm.le)]
    unfold step
    split
    · exact hf _ ‹_›
    · rfl

theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d

def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨(r.walk d).2,(r.ok d).short⟩, r.mark (r.root d))

private theorem read (l : D → Label M b) (d : D) :
    Check (r.key d) (r.mark d) (l d) (l (r.perm d)) ↔
    Walk.Local r.priorityOf r.follow (fun w => (l w).1.val) (fun w => (l w).2.1.val) d ∧
    ((l d).1 = r.key d → (l d).2.2 = r.mark d) ∧
    (r.mark d = none → (l (r.perm d)).1 = (l d).1 ∧ (l (r.perm d)).2.2 = (l d).2.2) := by
  cases e : r.mark d <;> simp [Check,Walk.Local,priorityOf,follow,step,e]

theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  refine (r.read r.label d).mpr ⟨(r.ok d).toCheck, fun e => ?_, fun hm => ?_⟩
  · exact congrArg r.mark (r.inj e)
  · simp [label,r.root_next d hm]

theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  have k (d) := (r.read l d).mp (h d)
  have score := Walk.unique (fun d => (k d).1) (fun d => (r.ok d).toCheck)
  funext d
  refine Prod.ext (Fin.ext (score d).1) (Prod.ext (Fin.ext (score d).2) ?_)
  rw [← r.invariant (fun x => (l x).2.2) (fun x hx => ((k x).2.2 hx).2) d]
  exact (k _).2.1 (Fin.ext ((score _).1.trans (congrArg r.priorityOf (r.root_root d))))

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i

include perm

/-- A paired table is determined by one value per internal edge and
one value at each terminal. -/
def slot (d : Dart V) := r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)

omit perm in
theorem paired_ext {x y : Dart V → ℚ} (hx : n.Paired x) (hy : n.Paired y)
    (e : ∀ d, n.slot r d → x d = y d) : x = y := by
  ext d
  by_cases hd : d ∈ n.boundary
  · exact e d (.inl ((n.marked r mark _).mp hd))
  rcases lt_trichotomy (r.key d) (r.key (n.g.flip d)) with h|h|h
  · exact e d (.inr h)
  · have zero (z) (hz : n.Paired z) : z d = 0 :=
      neg_eq_self.mp (by rw [← hz _ hd, ← r.inj h])
    rw [zero _ hx,zero _ hy]
  · rw [← neg_inj, ← hx d hd, ← hy d hd]
    exact e _ (.inr (by rwa [flip_flip]))

/-- A slot stores one orientation of an internal edge, or a terminal.
Read its opposite with negative sign. Unused stubs carry zero. -/
def fill : (Subtype (n.slot r) → ℚ) →ₗ[ℚ] (Dart V → ℚ) where
  toFun a d := if h : n.slot r d then a ⟨d,h⟩ else
    if h : n.slot r (n.g.flip d) then -a ⟨_,h⟩ else 0
  map_add' := by intros; funext; simp only [Pi.add_apply]; split_ifs <;> simp [add_comm]
  map_smul' := by intros; funext; simp only [Pi.smul_apply]; split_ifs <;> simp

omit perm in
theorem fill_paired (a : Subtype (n.slot r) → ℚ) : n.Paired (n.fill r a) := by
  intro d hd
  simp only [fill, LinearMap.coe_mk, AddHom.coe_mk,flip_flip]
  have : n.slot r d → ¬ n.slot r (n.g.flip d) := by
    simp [slot, ← n.marked r mark, hd, n.other hd]
    exact fun h => h.le
  split_ifs <;> simp_all

omit perm in
theorem fill_eq {x : Dart V → ℚ} (hx : n.Paired x) :
    n.fill r (fun d => x d.val) = x :=
  n.paired_ext r mark (n.fill_paired r mark _) hx fun _ h => dite_eq_left h

abbrev Root (r : Runs (Dart V) M b) := {d // r.root d = d}
def read (r : Runs (Dart V) M b) (a : Root r → ℚ) (d : Dart V) :=
  a ⟨r.root d, r.root_root d⟩

theorem consistent (a : Root r → ℚ) : n.Matches (read r a) := by
  intro d hd
  have e : r.mark d = none := by simpa [n.marked r mark] using hd
  rw [← perm]
  exact congrArg a (Subtype.ext (r.root_next _ e))

variable [NeZero b] [Fintype V]

abbrev Closed := LinearMap.ker (vertexSum.comp (n.fill r))

omit perm [NeZero b] in
theorem closed_size {z : V → Dart V → ℚ} (hz : n.Routes z) :
    finrank ℚ (n.Closed r) + Nat.card V = Nat.card (Subtype (n.slot r)) := by
  let B := vertexSum.comp (n.fill r)
  have sur : Surjective B := by
    intro x
    refine ⟨∑ v, x v • (fun d => z v d.val), ?_⟩
    have unit (v : V) : B (fun d => z v d.val) = single v := by
      unfold B
      rw [LinearMap.comp_apply,n.fill_eq r mark (hz.pair v)]
      exact funext (hz.unit v)
    rw [map_sum]
    ext w
    simp [map_smul,unit,single]
  have e := B.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,add_comm] at e
  simpa [Closed,B,Nat.card_eq_fintype_card] using e

/-- Consecutive differences give a closed flow. Keep the first
terminal value to fix the additive constant. -/
def boundaryMap (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i) : (Root r → ℚ) →ₗ[ℚ] ((n.Closed r) × ℚ) where
  toFun a := (⟨fun d => deriv (read r a) d.val, by
    have h := n.flow_deriv (n.consistent r perm mark a)
    rw [LinearMap.mem_ker,LinearMap.comp_apply,n.fill_eq r mark h.neg]
    exact funext h.sum⟩,read r a (n.t 0))
  map_add' := by intros; ext <;> simp [read,deriv]; ring
  map_smul' := by intros; ext <;> simp [read,deriv,mul_sub]

omit [Fintype V] in
theorem boundary_injective : Injective (n.boundaryMap r perm mark) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  have eq := n.paired_ext r mark (n.flow_deriv (n.consistent r perm mark a)).neg
    (y := 0) (fun _ _ => by simp)
    (fun i hi => congrFun (congrArg (fun x => x.1.val) h) ⟨i,hi⟩)
  let c := read r a
  have h₀ : c (n.t 0) = 0 := congrArg Prod.snd h
  have fix (u : Dart V) : c (rot u) = c u := by
    simpa [deriv,c,sub_eq_zero] using congrFun eq u
  have hp' (v : V) : ∀ i : Port, c (v,i) = c (v,0) :=
    cycle_induction rfl (fun i ih => (fix (v,i)).trans ih)
  have hp (u : Dart V) : c u = c (u.1,0) := hp' _ _
  funext i
  change a i = 0
  have j : c i.val = a i := congrArg a (Subtype.ext i.property)
  rw [← j, ← h₀,hp i.val,hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c (v,0)) ?_
  intro u
  by_cases hu : u ∈ n.boundary
  · rw [n.fixed_of_mem u hu]
  · have b : c (rot u) = c (n.g.flip u) := n.cross (n.consistent r perm mark a) hu
    rw [← hp u, ← hp (n.g.flip u), ← b, fix]

theorem criterion_runs {z : V → Dart V → ℚ} (hz : n.Routes z) :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  let D := n.boundaryMap r perm mark
  have hi := n.boundary_injective r perm mark
  have rank : Surjective D ↔
      Nat.card (Root r) + Nat.card V = Nat.card (Subtype (n.slot r)) + 1 := by
    rw [← n.closed_size r mark hz,add_right_comm _ (Nat.card V) 1,add_left_inj]
    simp only [Nat.card_eq_fintype_card, ← finrank_pi (R := ℚ),← finrank_self ℚ,← finrank_prod]
    exact ⟨fun e => (LinearEquiv.ofBijective D ⟨hi,e⟩).finrank_eq,
      fun e => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hi⟩
  constructor
  · intro h
    have lift (x : n.Closed r × ℚ) : ∃ a, D a = x ∧ n.Follows (read r a) := by
      have hx : n.g.Flow n.boundary (n.fill r x.1.val) :=
        ⟨fun v => congrFun (show vertexSum (n.fill r x.1.val) = 0 from x.1.property) v,
          n.fill_paired r mark _⟩
      obtain ⟨c,hc,gr,zero,go⟩ := n.integrate hz h _ hx x.2
      let a (i : Root r) := c i.val
      have gt : read r a = c := funext fun i =>
        r.invariant c (fun d hd => by rw [perm]; exact hc _ (by simp [n.marked r mark,hd])) i
      refine ⟨a,Prod.ext (Subtype.ext (funext fun i => ?_)) ?_,by rwa [gt]⟩
      · change deriv (read r a) i.val = x.1.val i
        rw [gt,gr]
        exact dite_eq_left i.property
      · change read r a (n.t 0) = x.2
        rwa [gt]
    refine ⟨rank.mp fun x => ?_,?_⟩
    · obtain ⟨u,hu,_⟩ := lift x
      exact ⟨u,hu⟩
    intro d i hd
    obtain rfl := (mark d i).mp hd
    let a (v : Root r) : ℚ := if v.val = n.t (i+1) then 1 else 0
    obtain ⟨u,hu,hu'⟩ := lift (D a)
    rw [hi hu] at hu'
    have fix : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    change r.mark (r.root _) = _
    rw [mark,perm]
    simpa [read,a,fix] using hu' i
  · rintro ⟨count,ord⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    have closed : (fun d : Subtype (n.slot r) => (u d.val).1) ∈ n.Closed r := by
      rw [Closed, LinearMap.mem_ker, LinearMap.comp_apply, n.fill_eq r mark (x:=fun d => (u d).1) hx.neg]
      exact funext hx.sum
    obtain ⟨a,h⟩ := rank.mpr count (⟨_,closed⟩,0)
    have e : deriv (read r a) = fun d => (u d).1 :=
      n.paired_ext r mark (n.flow_deriv (n.consistent r perm mark a)).neg hx.neg
        (fun i h' => congrFun (congrArg (fun x => x.1.val) h) ⟨i,h'⟩)
    have hf : n.Follows (read r a) := by
      intro i
      have j : r.root (r.perm (n.t i)) = n.t (i+1) :=
        (mark _ _).mp (ord _ i ((mark _ i).mpr rfl))
      rw [← perm]
      apply congrArg a
      exact Subtype.ext (j.trans (r.root_stop _ ((n.marked r mark _).mp (n.mem _))).symm)
    exact n.integrated_area (n.consistent r perm mark a) hf _ _ e hy

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
