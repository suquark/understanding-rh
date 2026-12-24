module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.RingSpec
public import RH.Tensor.Planar.CycleCable
public import RH.Tensor.Grammar.GrammarKnit

/-!
Each call fixes a common pin and the three cable words at every site.
The terminals of a site panel carry the header first, followed by the
three words in cable order. Only site zero at each address receives its
input bit. The other sites at that address receive zero.

A record consists of a header and one row of the site panel. Comparing
records along internal edges propagates the header. Comparing cable
ends checks the peer site, the pin, the two directions and the reversed
bit position.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Classical
variable (s : Scale)

def network : Network (Site s) := ⟨near s,rev,rfl,rev_rev,near_rev s⟩
abbrev headerLen := (headerCodec s).len
abbrev arity := headerLen s + 3*s.n

def headerBit (h : Header s) (i : Fin (headerLen s)) : Bool :=
  (headerCodec s).val h ((Finite.equivFin _).symm i)

def early (i : Fin (headerLen s)) : Fin (arity s) := Fin.castAdd _ i
abbrev cable (i : Dir) (j : Fin s.n) : Fin (arity s) := Network.cableTerm (headerLen s) i j

def ask (u : Invoc s) : Fin (arity s) → Bool :=
  Fin.addCases (headerBit s u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

@[simp] theorem ask_early (u : Invoc s) (i : Fin (headerLen s)) :
    ask s u (early s i) = headerBit s u.1 i := by simp [ask,early]

@[simp] theorem ask_cable (u : Invoc s) (i : Dir) (j : Fin s.n) :
    ask s u (cable s i j) = u.2 i j := by
  rw [ask, cable, Network.cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]

theorem terminal_cases (t : Fin (arity s)) :
    (∃ a, t = early s a) ∨ ∃ i j, t = cable s i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩

theorem ask_inj : Function.Injective (ask s) := by
  intro x y h
  apply Prod.ext
  · apply (headerCodec s).inj
    funext i
    obtain ⟨a,rfl⟩ := (Finite.equivFin _).symm.surjective i
    exact (ask_early s x a).symm.trans ((congrFun h (early s a)).trans (ask_early s y a))
  · funext i j
    simpa using congrFun h (cable s i j)

abbrev Call := s.Pin × Wiring s

def invoke (x : s.Input) (c : Call s) (p : Site s) : Invoc s :=
  (header x c.1 p,c.2.val p)

def query (x : s.Input) (c : Call s) (p : Site s) : Fin (arity s) → Bool :=
  ask s (invoke s x c p)

def origin : Site s := (fun _ => false,first s)

theorem query_inj (x : s.Input) : Function.Injective (query s x) := by
  intro c d h
  have h' (p : Site s) : invoke s x c p = invoke s x d p := ask_inj s (congrFun h p)
  apply Prod.ext
  · exact congrArg (fun u => u.1.2.2) (h' (origin s))
  · exact Subtype.ext (funext fun p => congrArg Prod.snd (h' p))

def shift (i : s.Pin) : ℤ := -(i.1.val : ℤ)
theorem shift_nonpos (i : s.Pin) : shift s i ≤ 0 := by simp [shift]

structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit (arity s) D
  gate : CostGate D

namespace Bus

attribute [instance] finite

variable {s : Scale} (B : Bus s)

/-! ## Local checks on site records -/

abbrev Record := Header s × B.kit.R

def root : Fin (arity s) := ⟨0,B.kit.pos⟩

def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)

theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff

def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (early s a) → B.kit.bit r.2 = headerBit s r.1 a

def Slot (d : Dart B.kit.R) (i : Dir) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (cable s i j) ∧ d.2 = 0

def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap

def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'

/-- The cable replaces a stub. Each end checks its own original socket.
The reverse directed check supplies the same condition at the other end. -/
def Bridge (d d' : Dart B.kit.R) (i : Dir) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' (rev i) j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d

abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)

def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = near s d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

def Woven {V : Type} (G : Map V) (f : V → B.Record) : Prop :=
  ∀ v, B.Preamble (f v) ∧ ∀ i, B.Linked (f v,i) (onDart f (G.flip (v,i)))

def Inputs (x : s.Input) (m : Multiset B.Record) : Prop :=
  ((m.filter fun r => B.marked r.2).map (fun r => (r.1.1,r.1.2.1))) =
    Multiset.tab fun p => (p,input x p)

/-- A call together with a compatible panel configuration at each site. -/
abbrev Deal (x : s.Input) :=
  Σ c : Call s, ∀ p, B.kit.Cfg (query s x c p)

variable {x : s.Input}

def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (header x t.1.1 p))

def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows

def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (shift s t.1.1) (B.cost t)

def exponent (t : B.Deal x) :=
  B.gate.exponent (shift s t.1.1) (B.cost t)

private theorem mmap_sum {I A C : Type} (S : Finset I) (m : I → Multiset A) (f : A → C) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

private theorem filter_sum {I A : Type} (S : Finset I) (m : I → Multiset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]

theorem records_rows (t : B.Deal x) (p : Site s) :
    ((B.records t).filter fun r => r.1.1 = p).map Prod.snd = (t.2 p).rows := by
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map, Multiset.map_map]
    simp [Function.comp_def, RingHost.header]
  · intro q _ h
    rw [Multiset.filter_map]
    simp [Function.comp_def, RingHost.header, h]

theorem records_inj (x : s.Input) : Function.Injective (B.records (x := x)) := by
  intro t t' h
  have he (p) : (t.2 p).rows = (t'.2 p).rows := by
    rw [← B.records_rows, ← B.records_rows, h]
  have hcall : t.1 = t'.1 := by
    apply query_inj s x
    funext p
    have h₁ := (t.2 p).valid
    have h₂ := (t'.2 p).valid
    rw [← he] at h₂
    have hne : (t.2 p).rows ≠ 0 := by
      intro h0
      simpa [h0, Knit.roots] using h₁.roots
    exact (Knit.existsUnique_valid h₁.bal h₁.roots.le hne).unique h₁ h₂
  rcases t with ⟨c,u⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg (Sigma.mk c) (funext fun p => Knit.Cfg.ext (he p))

theorem card_marked (m : Multiset B.kit.R) :
    (m.filter fun t => B.marked t).card = B.kit.roots m := by
  rw [Knit.roots, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr (fun t _ => (B.marked_iff t).trans eq_comm))

theorem marks (t : B.Deal x) {A : Type} (f : Header s → A) :
    ((B.records t).filter fun r => B.marked r.2).map (fun r => f r.1) =
      Multiset.tab fun p => f (header x t.1.1 p) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  change (((t.2 p).rows.filter fun r => B.marked r).map (fun _ => f (header x t.1.1 p))) = _
  simp [B.card_marked, (t.2 p).valid.roots]

theorem inputs (t : B.Deal x) : B.Inputs x (B.records t) :=
  B.marks t (fun h => (h.1,h.2.1))

theorem sum_cost (t : B.Deal x) :
    ((B.records t).map (fun r => B.kit.charge r.2)).sum = B.cost t := by
  simp only [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl

end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
