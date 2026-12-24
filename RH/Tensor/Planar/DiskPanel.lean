module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Planar.DiskBasic
import RH.Tensor.Planar.DiskEuler
import RH.Tensor.Separation.SeparatorTree

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the closed Euler certificate, and
one subtree sum for the Euler relation. The terminal order uses just
the two horizontal neighbours.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

def key (n : Fin M) (p : Port) : ℕ := 4*n.val + p.val

abbrev Tags (M : ℕ) := Port → Fin (4*M) × Fin (4*M)
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M

def code (d : Dart (Data M b)) := key d.1.2.1 d.2

def Generate (e : Env (Data M b)) :=
  ∀ p, let j := (e.nbr p).1.2.2 ((e.nbr p).2+1)
       let i := e.self.2.2 p
       Walk.Check (code (e.self,p)) i.1 i.2 [(j.1.val,j.2.val)]

/-- One face leader, one vertex and one representative of each edge
or fixed port. The full sum is four times the vertex count plus two. -/
def weight (e : Env (Data M b)) :=
  count (fun p => code (e.self,p) = (e.self.2.2 p).1.val) + 1 +
  count (fun p => code (e.self,p) ≤ code (e.nbr p))

theorem weight_le (e : Env (Data M b)) : weight e ≤ 9 :=
  Nat.add_le_add (Nat.succ_le_succ (count_le _)) (count_le _)

section Data
variable [Fintype V] (G : Map V) (t : V → Option (Fin b))
    (name : V → Fin M) (hi : Injective name)

def view (c : V → Tags M) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

def serial (d : Dart V) := key (name d.1) d.2
local notation "k" => serial name
local notation "E" => view G t name
local notation "L" => leader G k

include hi

omit [Fintype V] in
theorem key_inj : Injective k := by
  rintro ⟨v,p⟩ ⟨w,q⟩ h
  have hp : p.val < 4 := p.isLt
  have hq : q.val < 4 := q.isLt
  simp only [serial,key] at h
  have : name v = name w ∧ p.val = q.val := ⟨Fin.ext (by omega),by omega⟩
  exact Prod.ext (hi this.1) (Fin.ext this.2)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  let F := Walk.run k (nextFace G) (Nat.card (Dart V))
  have ok (d) : Walk.Correct k (nextFace G) (Nat.card (Dart V)) d := Walk.correct _ _ le_rfl d
  have bound : Nat.card (Dart V) ≤ 4*M := by
    have h := Nat.card_le_card_of_injective name hi
    rw [Nat.card_fin] at h
    rw [Nat.card_prod, Nat.card_fin]
    omega
  have ht (d : Dart V) : (k) d < 4*M := by
    have : d.2.val < 4 := d.2.isLt
    unfold serial key
    omega
  refine ⟨fun v p => (⟨_,ht (F (v,p)).1⟩,⟨_,(ok (v,p)).short.trans_le bound⟩),
    fun v p => (ok (v,p)).toCheck, ?_⟩
  intro c hc
  have h (d : Dart V) : Walk.Local k (nextFace G) (fun x => (c x.1 x.2).1.val)
       (fun x => (c x.1 x.2).2.val) d := hc d.1 d.2
  funext v p
  have e := Walk.unique h (fun d => (ok d).toCheck) (v,p)
  exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)

variable [NeZero b]
theorem verify (hr : ∃! v, t v = some 0)
    {p : V → Separator.Parent.Label M}
    (tree : Separator.Parent.Valid G (fun v => decide (t v = some 0)) p)
    (c : V → Tags M) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔ G.PathOK t ∧ ∑ v, weight (E c v) = Fintype.card V*4+2 := by
  have conn := tree.preconn (by simpa using hr)
  have h (d : Dart V) : Walk.Local k (nextFace G) (fun x => (c x.1 x.2).1.val)
       (fun x => (c x.1 x.2).2.val) d := hc d.1 d.2
  have hit (d : Dart V) :
      code ((E c d.1).self,d.2) = ((E c d.1).self.2.2 d.2).1.val ↔ (L) d = d := by
    have e := Walk.unique h (fun d => (Walk.correct k (nextFace G) (le_refl _) d).toCheck) d
    change (k) d = (c d.1 d.2).1.val ↔ _
    rw [e.1]
    exact (key_inj name hi).eq_iff.trans eq_comm
  have num : ∑ v, weight (E c v) = Nat.card (Head G k) + Nat.card V + Nat.card (Position k G) := by
    unfold Head Position
    rw [← sum_count,← sum_count,Nat.card_eq_fintype_card (α:=V)]
    simp_rw [← hit]
    simp only [weight,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
    rfl
  obtain ⟨r,hr'⟩ := hr.exists
  rw [num, show Fintype.card V * 4 = Nat.card (Dart V) by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card], ← Map.Euler.criterion G k r (key_inj name hi) conn]
  exact ⟨fun h => ⟨h.path,h.closed⟩,fun ⟨u,g⟩ => ⟨conn,u.each hr,u,g⟩⟩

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
abbrev Packed (M _b : ℕ) := Row M × Tags M × Total M

/-- One extra natural number per vertex, with no copy of the global sum. -/
theorem packed_bound [NeZero b] : Nat.card (Packed M b) ≤ (M+b+2)^45 := by
  let u := M+b+2
  have hu : 3 ≤ u := by have := NeZero.ne b; omega
  have h10 : 10*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 10 ≤ 3^3).trans (Nat.pow_le_pow_left hu _))
  have hM : 4*M ≤ u^4 := by omega
  have ht : M*9+1 ≤ u^4 := by omega
  have hN : Nat.card (Row M) ≤ u^5 := by
    simp only [Row, Parent.Label, Port, Nat.card_prod, Nat.card_fin]
    rw [show 5 = 1+2+(1+1) by rfl, pow_add, pow_add, pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_left hu _)))
      (Nat.mul_le_mul (by omega) (by omega))
  simp only [Packed, Tags, Total, Nat.card_prod, Nat.card_fun, Nat.card_fin, Port] at hN ⊢
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM hM) 4) ht)).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega : 0 < u) (by decide)

variable [NeZero b]
def root (t : Option (Fin b)) := decide (t = some 0)

local notation "Local" => Env (Option (Fin b) × Packed M b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,x.2.1.2.2,x.2.2.1)

def balance (e : Local) :=
  e.self.2.2.2.val = weight (project e) + ∑ i,
    if Parent.sends (e.nbr i).1.2.1.1 (e.nbr i).2 then (e.nbr i).1.2.2.2.val else 0

structure FillTree (e : Local) : Prop where
  names : NameCheck (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project e)
  subtotal : balance e

def AcceptTree (e : Local) :=
  Map.PathTest (e.map Prod.fst) ∧ (root e.self.1 = true → e.self.2.2.2.val = e.self.2.1.2.1.val * 4 + 2)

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
      (c v).2.2.val = (n v).2.1.val * 4 + 2 ↔
        ∑ w, weight (e w) = Fintype.card V * 4 + 2 := by
    have h1 : (n v).2.1.val = Fintype.card V := by
      simpa using size.root_val htr hu v h
    have h2 : (c v).2.2.val = ∑ w, weight (e w) := subtot.root_val htr hu v h
    rw [h1,h2]
  rw [verify G t name hi hr htr p (fun v => (hc v).tags)]
  constructor
  · exact fun h v => ⟨h.1 v,fun hv => (eq v hv).mpr h.2⟩
  · intro h
    obtain ⟨v,hv⟩ := hu.exists
    exact ⟨fun w => (h w).1, (eq v hv).mp ((h v).2 hv)⟩

end Proof

/-- Each vertex reports a name, its face labels and a subtree sum. -/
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
