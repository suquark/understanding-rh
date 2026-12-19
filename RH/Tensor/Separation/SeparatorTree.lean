module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
import RH.Tensor.Diagonal.Walk
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import RH.Tensor.Separation.SeparatorSpec

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

namespace Parent

variable {M : ℕ}

/-- Distance and uphill port. -/
abbrev Label (M : ℕ) := Fin M × Port

def depth (c : Label M) : ℕ := c.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

variable {G : Map V} {root : V → Bool} {p : V → Label M}

theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl

/-- Uphill along port `i`. -/
abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

theorem Valid.reached (h : Valid G root p) (v : V) :
    ∃ x, root x = true ∧ G.Reach v x := by
  refine h.topDown (P := fun v => ∃ x, root x = true ∧ G.Reach v x)
    (fun w e => ⟨w, e, .refl _⟩) ?_ v
  rintro w i _ ⟨x, e, hx⟩
  exact ⟨x, e, (G.reach_flip (w,i)).symm.trans hx⟩

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := h.reached x
  obtain ⟨_, e', hy⟩ := h.reached y
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

private theorem Valid.walk (h : Valid G root p) (v) :
    Walk.Local (fun w => if root w then 0 else 1)
      (fun w => List.ofFn fun i => (G.flip (w,i)).1)
      (fun _ => 0) (fun w => depth (p w)) v := by
  refine ⟨Nat.zero_le _,fun e => (h.root_iff v).mp (by simpa using e.symm), ?_, ?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ⟨le_rfl, fun _ => (h v).1 i⟩
  · intro e
    exact ⟨_,List.mem_map_of_mem (List.mem_ofFn.mpr ⟨(p v).2,rfl⟩),rfl,
      ((h v).2.2 (by simpa using e)).1⟩

theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) : depth (p x) = depth (q x) := (Walk.unique h.walk hq.walk x).2
  intro v
  refine ⟨(d v).le, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [d, d]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)

theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)

theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  let goal (v) := if root v then 0 else 1
  let adj (v) : Port → V := fun i => (G.flip (v,i)).1
  let out v := List.ofFn (adj v)
  let pick := Walk.run goal out M
  have ok : ∀ v, Walk.Correct goal out M v := Walk.correct _ _ hm
  have mem {v w} : w ∈ out v ↔ G.Adj v w := List.mem_ofFn
  obtain ⟨r, er, _⟩ := hr
  have ends (v) : goal (pick v).1 = 0 := by
    have h : goal (pick v).1 ≤ goal (pick r).1 :=
      (hg v r).induct (P := fun w => goal (pick v).1 ≤ goal (pick w).1)
        le_rfl (fun w i ih => ih.trans ((ok w).adj _ (List.mem_map_of_mem (mem.mpr (G.adj_flip (w,i))))).1)
    exact Nat.eq_zero_of_le_zero ((h.trans (ok r).le).trans (by simp [goal,er]))
  let d v := (pick v).2
  have lip (v) (i) : d v ≤ d (adj v i) + 1 :=
    ((ok v).adj _ (List.mem_map_of_mem (mem.mpr (G.adj_flip (v,i))))).2 ((ends v).trans (ends _).symm)
  let f v i := d (adj v i)
  refine ⟨fun v => (⟨d v,(ok v).short⟩, if root v then 0 else Walk.uphill (f v)), fun v =>
    ⟨lip v, fun e => ⟨(ok v).zero ((ends v).trans (by simp [goal,e])), ite_eq_left e⟩, ?_⟩⟩
  intro e
  obtain ⟨z,hz,_,eq⟩ := (ok v).closer (by simpa [goal,e,pick] using ends v)
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨i,rfl⟩ := mem.mp hw
  have down : d v = f v (Walk.uphill (f v)) + 1 :=
    le_antisymm (lip _ _) ((Nat.succ_le_succ (Walk.uphill_le (f v) i).1).trans eq.ge)
  simp only [Map.env_self, Map.env_nbr, e, Bool.false_eq_true, ↓reduceIte]
  exact ⟨down,fun j hj => (Walk.uphill_le (f v) j).2 (Nat.succ.inj (down.symm.trans hj))⟩

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

/-- Each vertex takes the first place in its interval. The four child intervals
follow in port order, so a sum over names is just another subtree total. -/
theorem Prefix.sum [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) (f : ℕ → ℕ) :
    ∑ v, f (n v) = ∑ i ∈ Finset.range (Nat.card V), f i := by
  let pay (a b : ℕ) := ∑ i ∈ Finset.range b, f (a+i)
  have add (a b c) : pay a (b+c) = pay a b + pay (a+b) c := by
    simp only [pay, Finset.sum_range_add, Nat.add_assoc]
  have sub (v : V) (i : Port) :
      subpay G p (fun u => pay (n u) (s u)) v i =
        pay (n v + start G p s v i) (subpay G p s v i) := by
    by_cases h : child G p v i
    · simp only [subpay, ite_eq_left h, (hn v).2 i h]
    · simp [subpay, h, pay]
  have totals : Totals G p (fun v => f (n v)) (fun v => pay (n v) (s v)) := by
    intro v
    simp only [ht v, sub, start, Fin.sum_univ_four]
    simp +decide only [↓reduceIte, Nat.add_zero, zero_add, add, Nat.add_assoc]
    simp [pay]
  obtain ⟨r, er⟩ := hr.exists
  have size : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  simpa [pay, (hn r).1 er, size] using (totals.root_val hp hr r er).symm

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  have count (x : ℕ) :
      (Finset.univ.filter fun v => n v = x).card = if x < Nat.card V then 1 else 0 := by
    have occ := hn.sum hp ht hr (fun k => if k = x then 1 else 0)
    rw [Finset.sum_ite_eq'] at occ
    simp only [Finset.mem_range, Finset.sum_boole, Nat.cast_id] at occ
    exact occ
  constructor
  · intro v u e
    exact (Finset.card_le_one (s := Finset.univ.filter fun w => n w = n u)).mp
      (by rw [count]; split <;> decide) v (by simp [e]) u (by simp)
  · intro v
    have pos : 0 < (Finset.univ.filter fun w => n w = n v).card :=
      Finset.card_pos.mpr ⟨v, by simp⟩
    rw [count] at pos
    split at pos <;> omega

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
