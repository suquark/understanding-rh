module
public import RH.Tensor.Regroup.Schedule
public import RH.Tensor.Diagonal.SocketCharge
public import RH.Tensor.Separation.SoupCalculus
public import Mathlib.Data.Set.Finite.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
open Params
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {D : Type}

/-- The sparse external checks, before any panel is evaluated. A public row
may carry one display. A key corresponds to exactly one single-root panel. -/
structure Register (s : Scale) where
  Y : Type
  [finiteY : Fintype Y]
  [nonemptyY : Nonempty Y]
  data : Soup s
  [nonemptyKey : Nonempty data.Key]
  root : data.Row → Bool
  tag : data.Row → Option Y

attribute [instance] Register.finiteY Register.nonemptyY Register.nonemptyKey

namespace Register
variable (A : Register s)

abbrev Proposal := {m : Multiset A.data.Row // ∃ x, A.data.Valid x m}

instance proposals : Fintype A.Proposal := by
  have : Finite A.Proposal :=
    Multiset.finite_of_cardBound A.data.cap (fun _ h => h.choose_spec.size)
  exact Fintype.ofFinite _

abbrev Keys (e : A.Proposal) := {k : A.data.Key // k ∈ e.val.map A.data.key}

instance keys (e : A.Proposal) : Fintype (A.Keys e) := Fintype.ofFinite _

def atKey (m : Multiset A.data.Row) (k : A.data.Key) := Jobs.fiber A.data.key m k

def display (m : Multiset A.data.Row) (k : A.data.Key) : Multiset A.Y :=
  (A.atKey m k).filterMap A.tag

def accept (x : s.Input) (e : A.Proposal) (z : A.Keys e → Multiset A.Y) : Prop :=
  A.data.Valid x e.val ∧ ∀ k : A.Keys e, z k = A.display e.val k.val

def value (V : Kit 1 D) (g : V.R → Multiset A.Y) (G : CostGate D) (x : s.Input) :=
  ∑ e : A.Proposal, groups V g G (A.data.exponent e.val) (A.accept x e)

/-- Uniform bounds on the public proposals, including those with no
compatible numerical assignment inside the panels. -/
structure Valid : Prop where
  labels : Fintype.card A.Y ≤ 2^s.B 200
  unit : ∀ r, A.data.weight r = 1
  complete (x : s.Input) (m : Multiset A.data.Row) :
    (∀ d, A.data.charges m d + ∑ p, A.data.extCharge p (x p) d ≤
      (A.data.threshold d).toNat) → A.data.Valid x m
  cap : A.data.cap + terminals last s ≤ s.N * s.B (peak - gap/10)
  exterior : Fintype.card A.Proposal ≤ 2^terminals last s
  roots (e : A.Proposal) (k : A.Keys e) :
    ((A.atKey e.val k.val).filter (fun r => A.root r = true)).card = 1
  count (e : A.Proposal) : Fintype.card (A.Keys e) ≤ terminals posts s
  displays (e : A.Proposal) :
    (∑ k : A.Keys e, (A.display e.val k.val).card) ≤ terminals posts s

abbrev work (s : Scale) := s.B 20000
abbrev fuel (s : Scale) := s.B (10^500)

structure Format where
  base : A.data.FastData (work s) (fuel s)
  root_easy : Bit (work s) base.row.src (fuel s) A.root
  tag_easy : (Codec.tiny (Option A.Y)).Easy (work s) base.row.src (fuel s) A.tag
  exp_easy : Digits (work s) base.row.src (fuel s) A.data.exp
  exp_bound : ∀ r, (A.data.exp r).natAbs ≤ 2^fuel s

def Bound (V : Kit 1 D) (G : CostGate D) : Prop :=
  ∀ e : A.Proposal, ∀ u : A.Keys e → V.Cfg (fun _ => false),
    G.Accept (A.data.exponent e.val) (bill u) →
    (∑ i, (u i).rows.card) ≤ terminals last s ∧
    -(s.D:ℤ) ≤ G.exponent (A.data.exponent e.val) (bill u) ∧
    G.exponent (A.data.exponent e.val) (bill u) ≤ 0

def Packed (G : CostGate D) (V : Kit 1 D) (g : V.R → Multiset A.Y) (B : Soup s) : Prop :=
  ∀ x, B.val x = A.value V g G x

end Register
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark
end
end

/-! Public rows choose the exterior data. At each occupied key a second
kind of row describes a single-root panel. Opposite charges identify
its root and the multiset of displayed letters with the public claim. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical
variable {s : Scale} {D : Type}

def endpoint (V : Kit 1 D) (t : V.R × Port × Bool) : V.K :=
  let a := V.sock t.1 t.2.1
  if t.2.2 then a.1 else a.2

abbrev Color (V : Kit 1 D) := ↥(Set.range (endpoint V))

instance finiteColor (V : Kit 1 D) : Finite (Color V) := Set.finite_range _

theorem color_card (V : Kit 1 D) : Nat.card (Color V) ≤ Nat.card V.R * 8 :=
  (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := endpoint V))).trans
    (by simp [Nat.card_prod, Port])

def socket (V : Kit 1 D) (r : V.R) (p : Port) : Socket (Color V) :=
  (Set.rangeFactorization (endpoint V) (r,p,true),
   Set.rangeFactorization (endpoint V) (r,p,false))

def atZero (s : Scale) {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

variable (A : Register s) (G : CostGate D) (V : Kit 1 D) (g : V.R → Multiset A.Y)

abbrev Row := A.data.Row ⊕ (A.data.Key × V.R)
abbrev Names := Option A.Y × Bool
abbrev Local := Socket (Color V) ⊕ A.Names
abbrev Coord := A.data.Coord ⊕ D ⊕ Unit ⊕ (A.data.Key × A.Local V)

def claim (r : A.data.Row) : Option A.Y → ℤ
  | none => (A.root r).toNat
  | some y => if A.tag r = some y then 1 else 0

def given (r : V.R) : Option A.Y → ℤ
  | none => if V.terminal r = some 0 then 1 else 0
  | some y => (g r).count y

def announce (r : A.data.Row) (t : A.Names) := Soup.signs (A.claim r t.1) t.2
def confirm (r : V.R) (t : A.Names) := Soup.signs (-(A.given V g r t.1)) t.2

def leftLocal (r : A.data.Row) : A.Local V → ℤ :=
  Sum.elim 0 (A.announce r)

def rightLocal (r : V.R) : A.Local V → ℤ :=
  Sum.elim (socketCharge (socket V) r) (A.confirm V g r)

def keyed {K L : Type} (k : K) (f : L → ℤ) (u : K × L) : ℤ :=
  if u.1 = k then f u.2 else 0

def fault (r : V.R) : ℤ := if V.terminal r = some 0 ∧ V.bit r = true then 1 else 0

def leftCharge (r : A.data.Row) : A.Coord V → ℤ :=
  Sum.elim (A.data.charge r) (Sum.elim (fun d => G.slope d * A.data.exp r)
    (Sum.elim 0 (keyed (A.data.key r) (A.leftLocal V r))))

def rightCharge (u : A.data.Key × V.R) : A.Coord V → ℤ :=
  Sum.elim 0 (Sum.elim (V.charge u.2)
    (Sum.elim (fun _ => fault V u.2) (keyed u.1 (A.rightLocal V g u.2))))

abbrev output [Finite D] : Soup s where
  Row := A.Row V
  Coord := A.Coord V
  Key := Unit
  key _ := ()
  cap := s.N * s.B (peak-gap/10)
  charge := Sum.elim (A.leftCharge G V) (A.rightCharge V g)
  extCharge p b := Sum.elim (A.data.extCharge p b)
    (Sum.elim (atZero s (fun d => -G.limit d) p) 0)
  threshold := Sum.elim A.data.threshold (fun _ => false)
  exp := Sum.elim A.data.exp (fun u => V.charge u.2 G.τ)
  weight := Sum.elim (fun _ => 1) (fun u => V.wt u.2)
  weight_bound := by
    rintro (_|u)
    · simp
    · exact V.cheap u.2

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! Extract the public multiset and the private multiset at each key.
The multiplicity of a repeated private row is its multiplicity at that key. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical
variable {s : Scale} {D : Type} (A : Register s) (V : Kit 1 D)

def report : Multiset (A.Row V) →+ Multiset A.data.Row :=
  Jobs.total (Sum.elim (fun r => {r}) (fun _ => 0))

def body (k : A.data.Key) : Multiset (A.Row V) →+ Multiset V.R :=
  Jobs.total (Sum.elim (fun _ => 0) (fun u => if u.1 = k then {u.2} else 0))

@[simp] theorem report_left (r : A.data.Row) (m : Multiset (A.Row V)) :
    A.report V (.inl r ::ₘ m) = r ::ₘ A.report V m := by
  simp [report, Jobs.total]

@[simp] theorem report_right (q : A.data.Key × V.R) (m : Multiset (A.Row V)) :
    A.report V (.inr q ::ₘ m) = A.report V m := by
  simp [report, Jobs.total]

@[simp] theorem body_left (k : A.data.Key) (r : A.data.Row) (m : Multiset (A.Row V)) :
    A.body V k (.inl r ::ₘ m) = A.body V k m := by
  simp [body, Jobs.total]

@[simp] theorem body_right (k : A.data.Key) (q : A.data.Key × V.R) (m : Multiset (A.Row V)) :
    A.body V k (.inr q ::ₘ m) =
      if q.1 = k then q.2 ::ₘ A.body V k m else A.body V k m := by
  by_cases h : q.1 = k <;> simp [body, Jobs.total, h]

theorem report_count (r : A.data.Row) (m : Multiset (A.Row V)) :
    (A.report V m).count r = m.count (.inl r) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => cases a <;> simp [Multiset.count_cons, ih]

theorem body_count (k : A.data.Key) (r : V.R) (m : Multiset (A.Row V)) :
    (A.body V k m).count r = m.count (.inr (k,r)) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rcases a with a | ⟨u,v⟩
    · simp [ih]
    by_cases h : u = k <;> simp [Multiset.count_cons, ih, h, Ne.symm]

theorem recover {m n : Multiset (A.Row V)} (f : A.report V m = A.report V n)
    (g : ∀ k, A.body V k m = A.body V k n) : m = n := by
  apply Multiset.ext.mpr
  rintro (r|⟨k,r⟩)
  · rw [← A.report_count, ← A.report_count, f]
  · rw [← A.body_count, ← A.body_count, g]

abbrev Run (e : A.Proposal) := A.Keys e → V.Cfg (fun _ => false)

def pack (e : A.Proposal) (u : A.Run V e) : Multiset (A.Row V) :=
  e.val.map Sum.inl + ∑ k : A.Keys e, (u k).rows.map (fun r => Sum.inr (k.val,r))

@[simp] theorem report_pack (e : A.Proposal) (u : A.Run V e) :
    A.report V (A.pack V e u) = e.val := by
  rw [pack, map_add, map_sum]
  have a (m : Multiset A.data.Row) : A.report V (m.map Sum.inl) = m := by
    induction m using Multiset.induction_on <;> simp_all
  have b (k : A.data.Key) (m : Multiset V.R) :
      A.report V (m.map (fun r => Sum.inr (k,r))) = 0 := by
    induction m using Multiset.induction_on <;> simp_all
  simp [a,b]

theorem body_pack (e : A.Proposal) (u : A.Run V e) (k : A.data.Key) :
    A.body V k (A.pack V e u) =
      ∑ i : A.Keys e, if i.val = k then (u i).rows else 0 := by
  rw [pack, map_add, map_sum]
  have a (m : Multiset A.data.Row) : A.body V k (m.map Sum.inl) = 0 := by
    induction m using Multiset.induction_on <;> simp_all
  have b (j : A.data.Key) (m : Multiset V.R) :
      A.body V k (m.map (fun r => Sum.inr (j,r))) = if j = k then m else 0 := by
    by_cases h : j = k <;> induction m using Multiset.induction_on <;> simp_all
  simp [a,b]

@[simp] theorem body_hit (e : A.Proposal) (u : A.Run V e) (k : A.Keys e) :
    A.body V k.val (A.pack V e u) = (u k).rows := by
  rw [body_pack, Finset.sum_eq_single_of_mem k (Finset.mem_univ _), ite_eq_left rfl]
  exact fun i _ hi => ite_eq_right (fun eq => hi (Subtype.ext eq))

theorem body_miss (e : A.Proposal) (u : A.Run V e) (k : A.data.Key)
    (hk : k ∉ e.val.map A.data.key) : A.body V k (A.pack V e u) = 0 := by
  rw [body_pack]
  refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  intro eq
  exact hk (eq ▸ i.property)

theorem atKey_zero (m : Multiset A.data.Row) (k : A.data.Key)
    (hk : k ∉ m.map A.data.key) : A.atKey m k = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  obtain ⟨h,e⟩ := (Jobs.mem_fiber _).mp hr
  exact hk (Multiset.mem_map.mpr ⟨r,h,e⟩)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! Recover the arithmetic tests at one key. One pair of signed
coordinates compares root counts. Another pair for each displayed letter
compares multiplicities, including repetitions of a letter. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical
variable {s : Scale} {D : Type} (A : Register s) (V : Kit 1 D) (g : V.R → Multiset A.Y)

theorem balanced (m : Multiset V.R) :
    Bal (socket V) m ↔ Bal V.sock m := by
  obtain ⟨U,_,f,rfl⟩ := Multiset.exists_tab m
  rw [bal_tab, bal_tab]
  refine exists_congr fun G => forall_congr' fun d => ?_
  simp [onPorts, socket, Prod.ext_iff, Subtype.ext_iff, endpoint]

def declarations (m : Multiset A.data.Row) : Option A.Y → ℤ
  | none => (m.filter (fun r => A.root r = true)).card
  | some y => (m.filterMap A.tag).count y

def displays (n : Multiset V.R) : Option A.Y → ℤ
  | none => V.roots n
  | some y => (n.bind g).count y

private theorem declarations_cons (r : A.data.Row) (m : Multiset A.data.Row) (t : Option A.Y) :
    A.declarations (r ::ₘ m) t = A.claim r t + A.declarations m t := by
  cases t with
  | none => cases h : A.root r <;> simp [declarations, claim, h, add_comm]
  | some y =>
    cases h : A.tag r with
    | none => simp [declarations, claim, h]
    | some z =>
      by_cases e : z = y <;> simp [declarations, claim, h, e, Ne.symm, add_comm]

private theorem displays_cons (r : V.R) (m : Multiset V.R) (t : Option A.Y) :
    A.displays V g (r ::ₘ m) t = A.given V g r t + A.displays V g m t := by
  cases t with
  | none =>
    change ((V.roots (r ::ₘ m) : ℕ) : ℤ) = _
    simp only [displays, given, Knit.roots, Multiset.map_cons, Multiset.count_cons]
    by_cases e : V.terminal r = some 0 <;> simp [e, Ne.symm, add_comm]
  | some y => simp [displays, given]

private theorem signed_add (a b : ℤ) (t : Bool) :
    Soup.signs (a+b) t = Soup.signs a t + Soup.signs b t := by
  cases t <;> simp [Soup.signs,add_comm]

private theorem left_total (m : Multiset A.data.Row) (c : A.Local V) :
    (m.map (A.leftLocal V)).sum c =
      Sum.elim (0 : Socket (Color V) → ℤ) (fun t : A.Names => Soup.signs (A.declarations m t.1) t.2) c := by
  induction m using Multiset.induction_on with
  | empty =>
    rcases c with c | ⟨(_|y),b⟩ <;> simp [declarations, Soup.signs]
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]
    rcases c with c | ⟨t,b⟩
    · simp [leftLocal]
    · simp only [leftLocal, Sum.elim_inr, announce, declarations_cons, signed_add]

private theorem right_total (n : Multiset V.R) (c : A.Local V) :
    (n.map (A.rightLocal V g)).sum c =
      Sum.elim (n.map (socketCharge (socket V))).sum
        (fun t : A.Names => Soup.signs (-(A.displays V g n t.1)) t.2) c := by
  induction n using Multiset.induction_on with
  | empty =>
    rcases c with c | ⟨(_|y),b⟩ <;> simp [displays, Soup.signs, Knit.roots]
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih]
    rcases c with c | ⟨t,b⟩
    · simp [rightLocal]
    · simp only [rightLocal, Sum.elim_inr, confirm, displays_cons,
        neg_add, signed_add]

theorem local_iff (m : Multiset A.data.Row) (n : Multiset V.R) :
    (∀ c, (m.map (A.leftLocal V)).sum c + (n.map (A.rightLocal V g)).sum c ≤ 0) ↔
      Bal V.sock n ∧ V.roots n = (m.filter (fun r => A.root r = true)).card ∧
      n.bind g = m.filterMap A.tag := by
  have cmp (a b : ℤ) : (∀ t, Soup.signs a t + Soup.signs (-b) t ≤ 0) ↔ b = a := by
    simp only [Bool.forall_bool, Soup.signs, Bool.false_eq_true, ↓reduceIte]
    omega
  simp only [left_total, right_total, Local, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_add, socketCharge_le_iff, balanced]
  simp only [Names, Prod.forall, cmp,
    Option.forall, declarations, displays, Int.ofNat_inj, Multiset.ext]

variable [Finite D] (G : CostGate D)

private theorem atKey_cons (r : A.data.Row) (m : Multiset A.data.Row) (k : A.data.Key) :
    A.atKey (r ::ₘ m) k = if A.data.key r = k then r ::ₘ A.atKey m k else A.atKey m k := by
  by_cases h : A.data.key r = k <;> simp [atKey, Jobs.fiber, h]

theorem local_sum (m : Multiset (A.Row V)) (k : A.data.Key) (c : A.Local V) :
    (A.output G V g).charges m (.inr (.inr (.inr (k,c)))) =
      ((A.atKey (A.report V m) k).map (A.leftLocal V)).sum c +
        ((A.body V k m).map (A.rightLocal V g)).sum c := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, atKey, Jobs.fiber]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ← Soup.charges, ih]
    rcases r with r | ⟨j,a⟩
    · change keyed (A.data.key r) (A.leftLocal V r) (k,c) + _ = _
      by_cases e : A.data.key r = k
      · simp only [keyed, e, ite_true, report_left, body_left, atKey_cons, Multiset.map_cons,
          Multiset.sum_cons, Pi.add_apply, add_assoc]
      · simp [keyed, atKey_cons, e, Ne.symm e]
    · change keyed j (A.rightLocal V g a) (k,c) + _ = _
      by_cases e : j = k
      · simp only [keyed, e, ite_true, report_right, body_right, Multiset.map_cons,
          Multiset.sum_cons, Pi.add_apply]
        exact add_left_comm ..
      · simp [keyed, e, Ne.symm e]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! Separate shared charges from the tests at a key. In particular
an empty public fibre cannot contribute a closed private component. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical

variable {s : Scale} {D : Type} (A : Register s) (V : Kit 1 D) (g : V.R → Multiset A.Y)

def privateCost : Multiset (A.Row V) →+ (D → ℤ) :=
  Jobs.total (Sum.elim (fun _ => 0) (fun u => V.charge u.2))

variable [Finite D] (G : CostGate D)

theorem public_sum (m : Multiset (A.Row V)) (c : A.data.Coord) :
    (A.output G V g).charges m (.inl c) = A.data.charges (A.report V m) c := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons a m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ← Soup.charges, ih]
    rcases a with a|u
    · rw [report_left, Soup.charges, Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
      rfl
    · rw [report_right]
      exact zero_add _

omit [Finite D] in
private theorem cost_left (r : A.data.Row) (m : Multiset (A.Row V)) :
    A.privateCost V (.inl r ::ₘ m) = A.privateCost V m := by simp [privateCost, Jobs.total]

omit [Finite D] in
private theorem cost_right (u : A.data.Key × V.R) (m : Multiset (A.Row V)) :
    A.privateCost V (.inr u ::ₘ m) = V.charge u.2 + A.privateCost V m := by simp [privateCost, Jobs.total]

theorem gate_sum (m : Multiset (A.Row V)) (d : D) :
    (A.output G V g).charges m (.inr (.inl d)) =
      A.privateCost V m d + G.slope d * A.data.exponent (A.report V m) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, Soup.exponent]
  | cons a m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ← Soup.charges, ih]
    rcases a with a|u
    · rw [report_left, cost_left, Soup.exponent, Soup.exponent, Multiset.map_cons,
        Multiset.sum_cons, mul_add]
      change G.slope d * A.data.exp a + (_ + _) = _
      exact add_left_comm ..
    · rw [report_right, cost_right, Pi.add_apply]
      exact (add_assoc ..).symm

theorem exponent_sum (m : Multiset (A.Row V)) :
    (A.output G V g).exponent m = G.exponent (A.data.exponent (A.report V m)) (A.privateCost V m) := by
  induction m using Multiset.induction_on with
  | empty => simp [CostGate.exponent, Soup.exponent]
  | cons a m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons, ← Soup.exponent, ih]
    rcases a with a|u
    · rw [report_left, cost_left, CostGate.exponent, CostGate.exponent,
        Soup.exponent, Soup.exponent, Multiset.map_cons, Multiset.sum_cons]
      exact (add_assoc ..).symm
    · rw [report_right, cost_right, CostGate.exponent, CostGate.exponent, Pi.add_apply]
      exact add_left_comm ..

def faults (m : Multiset (A.Row V)) :=
  (A.output G V g).charges m (.inr (.inr (.inl ())))

private theorem faults_left (r : A.data.Row) (m : Multiset (A.Row V)) :
    A.faults V g G (.inl r ::ₘ m) = A.faults V g G m := by
  rw [faults, Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
  exact zero_add _

private theorem faults_right (u : A.data.Key × V.R) (m : Multiset (A.Row V)) :
    A.faults V g G (.inr u ::ₘ m) = fault V u.2 + A.faults V g G m := by
  rw [faults, Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply]
  rfl

theorem faults_nonneg (m : Multiset (A.Row V)) : 0 ≤ A.faults V g G m := by
  induction m using Multiset.induction_on with
  | empty => simp [faults,Soup.charges]
  | cons a m ih =>
    rcases a with a|u
    · rwa [faults_left]
    rw [faults_right]
    exact add_nonneg (by unfold fault; split <;> decide) ih

theorem faults_iff (m : Multiset (A.Row V)) :
    A.faults V g G m ≤ 0 ↔ ∀ k, V.Exposes (fun _ => false) (A.body V k m) := by
  induction m using Multiset.induction_on with
  | empty => simp [faults, Soup.charges, Knit.Exposes]
  | cons a m ih =>
    rcases a with a|⟨j,r⟩
    · simp only [faults_left, body_left, ih]
    rw [faults_right]
    by_cases bad : V.terminal r = some 0 ∧ V.bit r = true
    · rw [fault, ite_eq_left bad]
      have h := A.faults_nonneg V g G m
      refine iff_of_false (by omega) ?_
      intro good
      have a := good j
      rw [body_right, ite_eq_left rfl] at a
      exact Bool.false_ne_true ((a r (Multiset.mem_cons_self ..) 0 bad.1).symm.trans bad.2)
    rw [fault, ite_eq_right bad, zero_add, ih]
    refine forall_congr' fun k => ?_
    by_cases e : j = k
    · rw [body_right, ite_eq_left e]
      have ok : ∀ i, V.terminal r = some i → V.bit r = false := by
        intro i h
        have a : i = 0 := Subsingleton.elim ..
        subst i
        exact Bool.eq_false_iff.mpr (fun he => bad ⟨h, he⟩)
      simp [Knit.Exposes]
      exact fun _ => ok 0
    · rw [body_right, ite_eq_right e]

def Tests (x : s.Input) (m : Multiset (A.Row V)) : Prop :=
  ∀ c, (A.output G V g).charges m c + ∑ p, (A.output G V g).extCharge p (x p) c ≤
    ((A.output G V g).threshold c).toNat

private theorem sum_atZero {C : Type} (v : C → ℤ) (c : C) :
    ∑ p, atZero s v p c = v c := by
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · simp [atZero]
  · intro p _ hp
    simp [atZero, hp]

def Same (m : Multiset (A.Row V)) (k : A.data.Key) : Prop :=
  Bal V.sock (A.body V k m) ∧
    V.roots (A.body V k m) = ((A.atKey (A.report V m) k).filter (fun r => A.root r = true)).card ∧
    (A.body V k m).bind g = A.display (A.report V m) k

theorem tests_iff (h : A.Valid) (x : s.Input) (m : Multiset (A.Row V)) :
    A.Tests V g G x m ↔
      A.data.Valid x (A.report V m) ∧
      G.Accept (A.data.exponent (A.report V m)) (A.privateCost V m) ∧
      (∀ k, V.Exposes (fun _ => false) (A.body V k m)) ∧
      (∀ k, A.Same V g m k) := by
  have pub : (∀ c, A.data.charges (A.report V m) c + ∑ p, A.data.extCharge p (x p) c ≤
      (A.data.threshold c).toNat) ↔ A.data.Valid x (A.report V m) :=
    ⟨h.complete x _, Soup.Valid.charges⟩
  have u (p : Unit → Prop) : (∀ a, p a) ↔ p () := ⟨fun h => h (), fun h _ => h⟩
  unfold Tests
  rw [Sum.forall, Sum.forall, Sum.forall, u, Prod.forall]
  simp only [public_sum, gate_sum, local_sum, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, Bool.toNat_false, Nat.cast_zero, sum_atZero,
    ← sub_eq_add_neg, sub_nonpos, pub, local_iff]
  rw [← A.faults_iff V g G m]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! The two kinds of rows contribute one combined exponent. Recombining
the public fields and all private rows never changes a multiplicity. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical

variable {s : Scale} {D : Type} (A : Register s) (V : Kit 1 D) (g : V.R → Multiset A.Y)
    (G : CostGate D)

theorem cost_pack (e : A.Proposal) (u : A.Run V e) :
    A.privateCost V (A.pack V e u) = bill u := by
  rw [pack, map_add, map_sum]
  have zero (m : Multiset A.data.Row) : A.privateCost V (m.map Sum.inl) = 0 := by
    induction m using Multiset.induction_on <;> simp_all [privateCost,Jobs.total]
  rw [zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (((u k).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem size_pack (e : A.Proposal) (u : A.Run V e) :
    (A.pack V e u).card = e.val.card + ∑ k, (u k).rows.card := by
  simp [pack, Multiset.card_sum]

def Allows (x : s.Input) (e : A.Proposal) (u : A.Run V e) : Prop :=
  A.accept x e (fun k => (u k).rows.bind g) ∧ G.Accept (A.data.exponent e.val) (bill u)

variable [Finite D]

theorem weights_pack (e : A.Proposal) (u : A.Run V e) :
    (A.output G V g).weights (A.pack V e u) = ∏ k, V.weight (u k).rows := by
  let μ : Multiset (A.Row V) →+ Multiset ℤ :=
    { toFun := Multiset.map (A.output G V g).weight
      map_add' := by simp
      map_zero' := by simp }
  have left (m : Multiset A.data.Row) : (μ (m.map Sum.inl)).prod = 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons]
      change (((_ ::ₘ _).map (A.output G V g).weight)).prod = _
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (one_mul _).trans ih
  change (μ _).prod = _
  rw [pack, map_add, Multiset.prod_add, left, one_mul, map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  change (((u k).rows.map _).map (A.output G V g).weight).prod = _
  rw [Multiset.map_map]
  rfl

theorem exp_pack (e : A.Proposal) (u : A.Run V e) :
    (A.output G V g).exponent (A.pack V e u) = G.exponent (A.data.exponent e.val) (bill u) := by
  rw [exponent_sum, cost_pack, report_pack]

theorem term_pack (e : A.Proposal) (u : A.Run V e) :
    (A.output G V g).term (A.pack V e u) =
      (2:ℝ) ^ G.exponent (A.data.exponent e.val) (bill u) *
        ((∏ k, V.weight (u k).rows : ℤ) : ℝ) := by
  rw [Soup.term, exp_pack, weights_pack]

theorem packed_valid (h : A.Valid) (bound : A.Bound V G)
    (x : s.Input) (e : A.Proposal) (u : A.Run V e)
    (pass : A.Allows V g G x e u) : (A.output G V g).Valid x (A.pack V e u) := by
  obtain ⟨⟨ok, tags⟩,gate⟩ := pass
  obtain ⟨count,lo,hi⟩ := bound e u gate
  refine ⟨(A.size_pack V e u).trans_le ((Nat.add_le_add ok.size count).trans h.cap),
    lo.trans_eq (A.exp_pack V g G e u).symm, (A.exp_pack V g G e u).trans_le hi,
    (A.tests_iff V g G h x _).mpr ?_⟩
  rw [report_pack, cost_pack]
  refine ⟨ok, gate, ?_, ?_⟩
  · intro k
    by_cases hk : k ∈ e.val.map A.data.key
    · let j : A.Keys e := ⟨k,hk⟩
      rw [show k = j.val from rfl, body_hit]
      exact (u j).valid.exposes
    rw [body_miss _ _ _ _ _ hk]
    simp [Knit.Exposes]
  intro k
  unfold Same
  rw [report_pack]
  by_cases hk : k ∈ e.val.map A.data.key
  · let j : A.Keys e := ⟨k,hk⟩
    rw [show k = j.val from rfl, body_hit]
    exact ⟨(u j).valid.bal, (u j).valid.roots.trans (h.roots e j).symm, tags j⟩
  rw [body_miss _ _ _ _ _ hk, display, atKey_zero _ _ _ hk]
  simp [Bal, sockets, Knit.roots]

/-- The soundness of a kit forces the private fibre over a missing key
to be empty. The converse would fail for a rule allowing rootless pieces. -/
theorem decode (h : A.Valid) (x : s.Input) (m : Multiset (A.Row V))
    (valid : (A.output G V g).Valid x m) :
    ∃ (e : A.Proposal) (u : A.Run V e), A.Allows V g G x e u ∧ A.pack V e u = m := by
  obtain ⟨ok, gate, off, fibres⟩ := (A.tests_iff V g G h x m).mp valid.charges
  let e : A.Proposal := ⟨A.report V m, x, ok⟩
  let u : A.Run V e := fun k =>
    ⟨A.body V k.val m, (fibres k.val).1, (fibres k.val).2.1.trans (h.roots e k), off k.val⟩
  have eq : A.pack V e u = m := by
    apply A.recover V (A.report_pack V e u)
    intro k
    by_cases hk : k ∈ e.val.map A.data.key
    · exact A.body_hit V e u ⟨k,hk⟩
    rw [body_miss _ _ _ _ _ hk]
    obtain ⟨bal, roots,_⟩ := fibres k
    rw [A.atKey_zero _ _ hk] at roots
    simp only [Multiset.filter_zero, Multiset.card_zero] at roots
    by_contra ne
    obtain ⟨_, valid⟩ := (Knit.existsUnique_valid bal (roots.le.trans (by decide)) (Ne.symm ne)).exists
    exact Nat.zero_ne_one (roots.symm.trans valid.roots)
  refine ⟨e,u,⟨⟨ok,fun k => (fibres k.val).2.2⟩,?_⟩,eq⟩
  rw [← A.cost_pack V e u,eq]
  exact gate

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! Group every accepted multiset by the public rows and then by the
single-root panels at its occupied keys. Each contributes once. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Classical

variable {s : Scale} {D : Type} [Finite D] (A : Register s)
    (h : A.Valid) (G : CostGate D) (V : Kit 1 D) (g : V.R → Multiset A.Y)

abbrev Accepted (x : s.Input) (e : A.Proposal) :=
  {u : A.Run V e // A.Allows V g G x e u}

def packConfig (bound : A.Bound V G) (x : s.Input)
    (p : Σ e, A.Accepted G V g x e) : (A.output G V g).Config x :=
  ⟨A.pack V p.1 p.2.val, A.packed_valid V g G h bound x p.1 p.2.val p.2.property⟩

include h in
theorem exactly_once (bound : A.Bound V G) (x : s.Input) :
    Function.Bijective (A.packConfig h G V g bound x) := by
  constructor
  · rintro ⟨e,u⟩ ⟨f,v⟩ eq
    have both : A.pack V e u.val = A.pack V f v.val := congrArg Subtype.val eq
    have same : e = f := Subtype.ext
      ((A.report_pack V e _).symm.trans ((congrArg (A.report V) both).trans (A.report_pack V f _)))
    subst f
    have : u = v := by
      apply Subtype.ext
      funext k
      apply Knit.Cfg.ext
      exact (A.body_hit V e _ k).symm.trans
        ((congrArg (A.body V k.val) both).trans (A.body_hit V e _ k))
    subst v
    rfl
  · rintro ⟨m, valid⟩
    obtain ⟨e,u,ok,eq⟩ := A.decode V g G h x m valid
    exact ⟨⟨e,⟨u,ok⟩⟩,Subtype.ext eq⟩

private theorem same_univ {X : Type} {f g : Fintype X} :
    @Finset.univ X f = @Finset.univ X g := by rw [Subsingleton.elim f g]

theorem accepted_sum (x : s.Input) (e : A.Proposal) :
    ∑ u : A.Accepted G V g x e, (A.output G V g).term (A.pack V e u.val) =
      groups V g G (A.data.exponent e.val) (A.accept x e) := by
  let term (u : A.Run V e) := (A.output G V g).term (A.pack V e u)
  have mask : ∑ u : A.Accepted G V g x e, term u.val =
      ∑ u : A.Run V e, if A.Allows V g G x e u then term u else 0 := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := A.Allows V g G x e) _ (by simp)]
  rw [show (∑ u : A.Accepted G V g x e, (A.output G V g).term (A.pack V e u.val)) = _ from mask]
  unfold groups read Step.selected
  refine Finset.sum_congr same_univ fun u _ => ?_
  simp only [Allows, term, term_pack, CostGate.coeff, ite_mul, zero_mul, ite_and]

include h in
/-- Arithmetic equality does not require a bound on the number of
displays emitted by one private row. The bound is used for the listing. -/
theorem packed (bound : A.Bound V G) : A.Packed G V g (A.output G V g) := by
  intro x
  let equiv := Equiv.ofBijective _ (A.exactly_once h G V g bound x)
  unfold Soup.val
  rw [← finsum_comp_equiv equiv, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun e _ => A.accepted_sum G V g x e

include h in
theorem output_eq (_one : ∀ r, (g r).card ≤ 1) (bound : A.Bound V G) :
    A.Packed G V g (A.output G V g) :=
  A.packed h G V g bound

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end
