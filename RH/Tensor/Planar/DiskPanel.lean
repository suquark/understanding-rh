module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.DiskBasic
import RH.Tensor.Planar.DiskEuler
import RH.Tensor.Separation.SeparatorTree

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
one subtree sum for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega

section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    (R).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, (R).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0)
    {p : V → Separator.Parent.Label M}
    (tree : Separator.Parent.Valid G (fun v => decide (t v = some 0)) p) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G R ∧ (R).Ordered := by
  have conn : G.Preconn := tree.preconn (by simpa using hr)
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    have paths := n.routes (p := p) tree (fun v h => (each 0).unique (by simpa using h) (hf 0))
    apply n.criterion_runs R rfl _ paths
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun ((R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact (R).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  simp [generate_iff G t name hi]

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0)
    {p : V → Separator.Parent.Label M}
    (tree : Separator.Parent.Valid G (fun v => decide (t v = some 0)) p)
    (c : V → Tags M b) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔
      (∀ v, Verify (E c v)) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := E (fun v p => (R).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ (R).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => (R).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg (R).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G R := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => (R).root (v,p) = (v,p)) + 1 := by
      simp_rw [← (R).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr tree, test, cnt]
  tauto

end Data

open Separator

abbrev Row (M : ℕ) := Parent.Label M × Fin (M+1) × Fin M

/-- Use the same tree to compute subtree sizes, assign consecutive names,
and sum the face and edge counts below. -/
def NameCheck (e : Env (Row M)) (r : Bool) : Prop :=
  let size (i : Port) := if Parent.sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
  Parent.Test (e.map Prod.fst) r ∧
  e.self.2.1.val = 1 + ∑ i, size i ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, Parent.sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then size j else 0)

section Names
variable {G : Map V} {r : V → Bool}

theorem checked (c : V → Row M) (h : ∀ v, NameCheck (G.env c v) (r v)) :
    Parent.Valid G r (fun v => (c v).1) ∧
    Parent.Totals G (fun v => (c v).1) (fun _ => 1) (fun v => (c v).2.1.val) ∧
    Parent.Prefix G r (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2.1, fun v => (h v).2.2⟩

theorem names [Fintype V] (hm : Nat.card V ≤ M) (hr : ∃! v, r v = true) (hg : G.Preconn) :
    ∃! c : V → Row M, ∀ v, NameCheck (G.env c v) (r v) := by
  obtain ⟨p, hp⟩ := Parent.exists_valid hm hg hr
  obtain ⟨s, ht, uniq⟩ := Parent.totals hp (fun _ => 1)
  obtain ⟨n, hn⟩ := Parent.prefix_exists hp s
  have size (v) : s v ≤ Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.bound hp hr v
  let c (v) : Row M := (p v, ⟨s v, Nat.lt_succ_of_le ((size v).trans hm)⟩,
    ⟨n v, ((hn.numbering hp ht hr).2 v).trans_le hm⟩)
  refine ⟨c, fun v => ⟨hp v, ht v, hn v⟩, ?_⟩
  intro d hd
  obtain ⟨hp', ht', hn'⟩ := checked d hd
  have ep := hp'.unique hp
  rw [ep] at ht'
  have es := uniq _ ht'
  rw [ep, es] at hn'
  exact funext fun v => Prod.ext (congrFun ep v)
    (Prod.ext (Fin.ext (congrFun es v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))

end Names

abbrev Total (M : ℕ) := Fin (M*9+1)
abbrev Packed (M b : ℕ) := Row M × Tags M b × Total M

/-- One extra natural number per vertex, with no copy of the global sum. -/
theorem packed_bound [NeZero b] : Nat.card (Packed M b) ≤ (M+b+2)^45 := by
  let u := M+b+2
  have hu : 3 ≤ u := by have := NeZero.ne b; omega
  have h10 : 10*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 10 ≤ 3^3).trans (Nat.pow_le_pow_left hu _))
  have hM : 8*M ≤ u^4 := by omega
  have ht : M*9+1 ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN : Nat.card (Row M) ≤ u^5 := by
    simp only [Row, Parent.Label, Port, Nat.card_prod, Nat.card_fin]
    rw [show 5 = 1+2+(1+1) by rfl, pow_add, pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_left hu _)))
      (Nat.mul_le_mul (by omega) (by omega))
  simp only [Packed, Tags, Total, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port] at hN ⊢
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4) ht)).trans
  simp only [← pow_add, ← pow_mul]
  exact le_rfl

variable [NeZero b]
def root (t : Option (Fin b)) := decide (t = some 0)

local notation "Local" => Env (Option (Fin b) × Packed M b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,x.2.1.2.2,x.2.2.1)

/-- Euler count shifted to a nonnegative weight at each vertex. -/
def weight (e : Env (Data M b)) : ℕ := left e + (4 - right e)

omit [NeZero b] in
theorem weight_exact (e : Env (Data M b)) : weight e + right e = left e + 4 := by
  exact (Nat.add_assoc ..).trans (congrArg _ (Nat.sub_add_cancel (count_le _)))

omit [NeZero b] in
theorem weight_le (e : Env (Data M b)) : weight e ≤ 9 := by
  have h : left e ≤ 5 := Nat.succ_le_succ (count_le _)
  unfold weight
  omega

def balance (e : Local) :=
  e.self.2.2.2.val = weight (project e) + ∑ i,
    if Parent.sends (e.nbr i).1.2.1.1 (e.nbr i).2 then (e.nbr i).1.2.2.2.val else 0

structure FillTree (e : Local) : Prop where
  names : NameCheck (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project e)
  subtotal : balance e

def AcceptTree (e : Local) :=
  Verify (project e) ∧ (root e.self.1 = true → e.self.2.2.2.val = e.self.2.1.2.1.val * 4 + 1)

section Proof
variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → Packed M b) (v : V) : Local := G.env (fun x => (t x,c x)) v

include hr
omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

theorem unique_tree (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c : V → Packed M b, ∀ v, FillTree (loc G t c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := names hm hu conn
  obtain ⟨htree, size, prefixOK⟩ := checked n hn
  let name (v) := (n v).2.2
  have hi : Injective name := fun _ _ e => (prefixOK.numbering htree size hu).1 (congrArg Fin.val e)
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := Parent.totals htree (weight ∘ e)
  have bound (v : V) : a v ≤ M*9 := by
    apply (ha.bound htree hu v).trans
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => weight_le (e i))).trans
      (by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right 9 hm)
  let z (v : V) : Total M := ⟨a v, Nat.lt_succ_of_le (bound v)⟩
  refine ⟨fun v => (n v,p v,z v), fun v => ⟨hn v,hp v,ha v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.val) = a := ua _ fun v => (hc v).subtotal
  exact funext fun v => Prod.ext rfl (Prod.ext rfl (Fin.ext (congrFun ha' v)))

theorem sound_tree (c : V → Packed M b) (hc : ∀ v, FillTree (loc G t c v)) :
    (G.Panel t ↔ ∀ v, AcceptTree (loc G t c v)) ∧
    Injective (fun v => (c v).1.2.2) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  let n := fun v => (c v).1
  obtain ⟨htr, size, prefixOK⟩ := checked (G := G) (r := root ∘ t) n (fun v => (hc v).names)
  let name v := (c v).1.2.2
  have hi : Injective name := fun _ _ e => (prefixOK.numbering htr size hu).1 (congrArg Fin.val e)
  refine ⟨?_,hi,by simpa using Nat.card_le_card_of_injective _ hi⟩
  let p v := (c v).2.1
  let e := view G t name p
  have subtot : Parent.Totals G (fun v => (n v).1) (weight ∘ e)
      (fun v => (c v).2.2.val) := fun v => (hc v).subtotal
  have eq (v : V) (h : root (t v) = true) :
      (c v).2.2.val = (n v).2.1.val * 4 + 1 ↔
        ∑ w, left (e w) = ∑ w, right (e w) + 1 := by
    have h1 : (n v).2.1.val = Fintype.card V := by
      simpa using size.root_val htr hu v h
    have h2 : (c v).2.2.val = ∑ w, weight (e w) := subtot.root_val htr hu v h
    have hv := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => weight_exact (e i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at hv
    omega
  rw [verify G t name hi hr htr p (fun v => (hc v).tags)]
  constructor
  · exact fun h v => ⟨h.1 v,fun hv => (eq v hv).mpr h.2⟩
  · intro h
    obtain ⟨v,hv⟩ := hu.exists
    exact ⟨fun w => (h w).1, (eq v hv).mp ((h v).2 hv)⟩

end Proof

/-- Each vertex reports a name, the face marks and a subtree sum. -/
public def Label (M b : ℕ) : Type := Packed M b

public instance {M b : ℕ} : Finite (Label M b) := by unfold Label; infer_instance

public def name (l : Label M b) : Fin M := (show Packed M b from l).1.2.2

public def accepts (e : Env (Option (Fin b) × Label M b)) : Prop :=
  FillTree e ∧ AcceptTree e

public theorem card : Nat.card (Label M b) ≤ (M+b+2)^45 := packed_bound

public theorem complete [Finite V] (G : Map V) (t : V → Option (Fin b))
    (hm : Nat.card V ≤ M) (h : G.Panel t) :
    ∃ c : V → Label M b, (∀ v, accepts (G.env (fun x => (t x,c x)) v)) ∧
      Injective (name ∘ c) ∧ ∀ d : V → Label M b,
        (∀ v, accepts (G.env (fun x => (t x,d x)) v)) → d = c := by
  let := Fintype.ofFinite V
  obtain ⟨c,hc,u⟩ := unique_tree G t (h.each 0) hm h.preconn
  obtain ⟨k,hi,_⟩ := sound_tree G t (h.each 0) c hc
  exact ⟨c,fun v => ⟨hc v,k.mp h v⟩,hi,fun q hq => u q (fun v => (hq v).1)⟩

end PanelChecker

open PanelChecker

/-- The vertex labels force a unique root and certify the whole panel. -/
public theorem HasPanelCert.rootStep {M b : ℕ} [NeZero b] {V : Type} [Finite V]
    (G : Map V) (t : V → Option (Fin b)) (c : V → PanelChecker.Label M b)
    (hc : ∀ v, accepts (G.env (fun x => (t x,c x)) v)) (hne : Nonempty V)
    (hr : Subsingleton {v // t v = some 0}) :
    G.Panel t ∧ Injective (PanelChecker.name ∘ c) ∧ Nat.card V ≤ M := by
  obtain ⟨v⟩ := hne
  have tree := (checked (G := G) (r := root ∘ t) (fun w => (show Packed M b from c w).1)
    (fun w => (hc w).1.names)).1
  obtain ⟨r,er,_⟩ := tree.reached v
  have e : t r = some 0 := by simpa [root] using er
  have hu : ∃! w, t w = some 0 :=
    ⟨r,e,fun w hw => congrArg Subtype.val (hr.1 ⟨w,hw⟩ ⟨r,e⟩)⟩
  let := Fintype.ofFinite V
  obtain ⟨h,k⟩ := sound_tree G t hu c (fun w => (hc w).1)
  exact ⟨h.mpr (fun w => (hc w).2),k⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
