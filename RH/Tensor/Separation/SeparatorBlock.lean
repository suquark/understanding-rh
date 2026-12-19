module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Separation.SeparatorTree
public import RH.Tensor.Separation.SeparatorProgress

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate each header across its block. All statistics share one rooted
tree. Each vertex stores only the sums in its own subtree. The leader
checks the header against the totals.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

variable {B : ℕ} {St : Type}

abbrev Row (M B : ℕ) (St : Type) := Parent.Label M × (St → Fin (M*B+1))

def read (e : Env (Row M B St)) (s : St) (i : Port) : ℕ :=
  if Parent.sends (e.nbr i).1.1 (e.nbr i).2 then ((e.nbr i).1.2 s).val else 0

def Check (e : Env (Row M B St)) (r : Bool) (w : St → ℕ) : Prop :=
  Parent.Test (e.map Prod.fst) r ∧
  ∀ s, (e.self.2 s).val = w s + ∑ i, read e s i

def Checks (G : Map V) (n p : V → Fin M) (w : V → St → ℕ)
    (a : V → Row M B St) : Prop :=
  ∀ v, Check (mask (G.env (fun u => (p u, a u)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → St → ℕ)
    (i) (b : {v // p v = i} → Row M B St) : Prop :=
  ∀ x, Check ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → St → ℕ) (a : V → Row M B St) :
    Checks G n p w a ↔ ∀ i, onFiber G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩

theorem vector [Fintype V] (G : Map V) (root : V → Bool) (hm : Nat.card V ≤ M)
    (hr : ∃! x, root x = true) (hg : G.Preconn) (w : V → St → ℕ) (hw : ∀ v s, w v s ≤ B) :
    ∃! c : V → Row M B St, ∀ v, Check (G.env c v) (root v) (w v) := by
  obtain ⟨q,hq⟩ := Parent.exists_valid hm hg hr
  choose u hu uniq using fun s => Parent.totals hq (fun v => w v s)
  have bound (s) : ∑ v, w v s ≤ M*B := calc
    _ ≤ ∑ _v : V, B := sum_le_sum fun v _ => hw v s
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
  let c (v : V) : Row M B St :=
    (q v, fun s => ⟨u s v, Nat.lt_succ_of_le (((hu s).bound hq hr v).trans (bound s))⟩)
  refine ⟨c, fun v => ⟨hq v, fun s => hu s v⟩, ?_⟩
  intro d hd
  have hdq : Parent.Valid G root (fun v => (d v).1) := fun v => (hd v).1
  have eq := hdq.unique hq
  refine funext fun v => Prod.ext (congrFun eq v) (funext fun s => Fin.ext ?_)
  have dt : Parent.Totals G (fun v => (d v).1) (fun v => w v s) (fun v => ((d v).2 s).val) :=
    fun v => (hd v).2 s
  rw [eq] at dt
  exact congrFun (uniq s _ dt) v

section
variable [Fintype V]

theorem chk (hn : Injective n) (hp : Led G n p) (w : V → St → ℕ) (hw : ∀ v s, w v s ≤ B) :
    ∃! a : V → Row M B St, Checks G n p w a := by
  have each (i) : ∃! b : {v // p v = i} → Row M B St, onFiber G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact vector _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i

theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → St → ℕ) {a : V → Row M B St} (ha : Checks G n p w a)
    (v) (hv : n v = p v) (s) :
    ((a v).2 s).val = ∑ u, if p u = p v then w u s else 0 := by
  let x : {u // p u = p v} := ⟨v,rfl⟩
  have fiber := (checks_iff ..).mp ha (p v)
  have valid : Parent.Valid (G.induce (p · = p v)) (fun y => decide (n y = p y))
      (fun y => (a y).1) := fun y => (fiber y).1
  have eq : Parent.Totals (G.induce (p · = p v)) (fun y => (a y).1)
      (fun y => w y s) (fun y => ((a y).2 s).val) := fun y => (fiber y).2 s
  refine (eq.root_val valid (fiberRoot hn hp _ x) x (by simpa [x] using hv)).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) (fun u => w u s)).symm

end

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (v : V) (s : St) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a v s else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

abbrev Label (M B : ℕ) (A St : Type) := A × Row M B St

def Test (e : Env (Fin M × Fin M × Label M B A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  Check (mask (e.map fun r => (r.2.1, r.2.2.2)))
    (decide (e.self.1 = head.self.1)) (R.weight head) ∧
  (e.self.1 = head.self.1 → R.check head.self.1 head.self.2 (fun s => (e.self.2.2.2.2 s).val))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label M B A St) : Prop :=
  ∀ v, Test R (G.env (fun u => (n u, p u, c u)) v)

variable {R} {c : V → Label M B A St}

theorem Valid.agree (hc : Valid R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid R G n p c) :
    Checks G n p (pay R G p (fun v => (c v).1)) (fun v => (c v).2) :=
  fun v => (hc v).2.1

variable [Fintype V]

theorem Valid.solution (hc : Valid R G n p c)
    (hn : Injective n) (hp : Led G n p) (h₀ : Fin M → A) (h₀ok : Solution R G p h₀) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dite_eq_left e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    obtain ⟨r, he, hn'⟩ := hp.leader v
    have hr := hn'.trans he.symm
    rw [← he, ← eq r, ← eq']
    have totals : (fun s => ((c r).2.2 s).val) = tot R G p (fun v => (c v).1) (p r) :=
      funext (total hn hp _ hc.chk r hr)
    rw [← totals]
    exact (hc r).2.2 hr
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dite_eq_right e]
    exact h₀ok i

theorem compile (hn : Injective n) (hp : Led G n p)
    {h : Fin M → A} (hh : Solution R G p h) (only : ∀ h', Solution R G p h' → h' = h) :
    ∃ c, Valid R G n p c ∧ (∀ d, Valid R G n p d → d = c) ∧
      ∀ v, (c v).1 = h (p v) := by
  obtain ⟨a, pass, uniq⟩ := chk hn hp (pay R G p (h ∘ p)) (fun _ _ => R.bound ..)
  let c v := (h (p v), a v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, pass v, ?_⟩, ?_, fun _ => rfl⟩
  · intro hr
    have totals : (fun s => ((a v).2 s).val) = tot R G p (h ∘ p) (p v) :=
      funext (total hn hp _ pass v hr)
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp h hh
    obtain rfl := only h' hh'
    exact funext fun v => Prod.ext (congrFun eq v) (congrFun (uniq _ (eq ▸ hd.chk)) v)

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
