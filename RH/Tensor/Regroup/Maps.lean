-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Grammar.GrammarSocket
public import RH.Tensor.Separation.SeparatorSpec
public import RH.Tensor.Planar.DiskBasic
public import RH.Tensor.Simulation.RingBus
public import RH.Tensor.Diagonal.MesoSpec

/-! Restore the crossing edges at the marked stubs of a cut map. Repeated
reports are allowed. The involution pairs occurrences, so its construction
does not require the eventual injectivity of the old vertex names. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Function
open scoped Classical

variable {V A : Type} {H G : Map V} {cut : Dart V → Prop}
    {here there : Dart V → A}

/-- On unmarked ports we keep the old edges, including genuine stubs.
On marked ports both ends are marked and the peer has the reported data. -/
structure Restores (H G : Map V) (cut : Dart V → Prop) (here there : Dart V → A) : Prop where
  inside (d : Dart V) : ¬ cut d → G.flip d = H.flip d
  outside (d : Dart V) : cut d → cut (G.flip d)
  peer (d : Dart V) : cut d → here (G.flip d) = there d

def reports [Finite V] (cut : Dart V → Prop) (here there : Dart V → A) :
    Multiset (Socket A) :=
  Multiset.tab fun d : Subtype cut => (here d.val, there d.val)

theorem restore [Finite V] (fixed : ∀ d, cut d → H.flip d = d)
    (ok : InBal (reports cut here there)) :
    ∃ G : Map V, Restores H G cut here there := by
  obtain ⟨f,hf,eq⟩ := (inBal_tab _).mp ok
  let flip (d : Dart V) := if h : cut d then (f ⟨d,h⟩).val else H.flip d
  have cross (d : Dart V) (h : cut d) : flip d = (f ⟨d,h⟩).val := dite_eq_left h
  have keep (d : Dart V) (h : ¬ cut d) : flip d = H.flip d := dite_eq_right h
  have inv : Involutive flip := by
    intro d
    by_cases c : cut d
    · rw [cross d c,cross _ (f ⟨d,c⟩).property]
      exact congrArg Subtype.val (hf ⟨d,c⟩)
    have no : ¬ cut (H.flip d) := fun h => c (H.involutive.injective (fixed _ h) ▸ h)
    rw [keep d c,keep _ no,H.flip_flip]
  refine ⟨⟨flip,inv⟩, keep, ?_, ?_⟩
  · intro d h
    change cut (flip d)
    rw [cross d h]
    exact (f ⟨d,h⟩).property
  · intro d h
    change here (flip d) = _
    rw [cross d h]
    exact congrArg Prod.fst (eq ⟨d,h⟩)

theorem Restores.balanced [Finite V] (h : Restores H G cut here there) :
    InBal (reports cut here there) := by
  let f (d : Subtype cut) : Subtype cut := ⟨G.flip d.val,h.outside d.val d.prop⟩
  refine (inBal_tab _).mpr ⟨f,fun d => Subtype.ext (G.flip_flip d.val),fun d => ?_⟩
  refine Prod.ext (h.peer d.val d.prop) ?_
  exact (h.peer _ (f d).prop).symm.trans (congrArg here (G.flip_flip d.val))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! Cut only the edges whose two endpoint keys differ. The four slots
at each vertex keep their original numbers. A report contains both
vertex labels and both port numbers, in the order seen from its end. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
open scoped Classical
variable {V I α : Type}

namespace Map
variable (G : Map V) (p : V → I)

def crosses (d : Dart V) := p d.1 ≠ p (G.flip d).1

theorem crosses_flip (d : Dart V) : G.crosses p (G.flip d) ↔ G.crosses p d := by
  simp only [crosses,flip_flip,ne_comm]

def cut : Map V where
  flip d := if G.crosses p d then d else G.flip d
  involutive d := by
    dsimp only
    by_cases h : G.crosses p d <;> simp [h,G.crosses_flip]

theorem cut_flip (d : Dart V) :
    (G.cut p).flip d = if G.crosses p d then d else G.flip d := rfl

theorem cut_key (d : Dart V) : p ((G.cut p).flip d).1 = p d.1 := by
  rw [G.cut_flip]
  split
  · rfl
  · exact (not_not.mp ‹¬ G.crosses p d›).symm

theorem cut_fixed (d : Dart V) (h : G.crosses p d) : (G.cut p).flip d = d :=
  ite_eq_left h

theorem cut_induce (i : I) :
    (G.cut p).induce (p · = i) = G.induce (p · = i) := by
  apply Map.ext
  funext d
  have h : p ((G.cut p).flip (d.1.val,d.2)).1 = i :=
    (G.cut_key p (d.1.val,d.2)).trans d.1.prop
  rw [(G.cut p).induce_flip_of_pos _ d h]
  by_cases he : p (G.flip (d.1.val,d.2)).1 = i
  · have nx : ¬ G.crosses p (d.1.val,d.2) := not_not.mpr (d.1.prop.trans he.symm)
    rw [G.induce_flip_of_pos _ d he]
    have e : (G.cut p).flip (d.1.val,d.2) = G.flip (d.1.val,d.2) := ite_eq_right nx
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Dart V => z.2) e)
  have x : G.crosses p (d.1.val,d.2) := fun eq => he (eq.symm.trans d.1.prop)
  rw [G.induce_flip_of_neg _ d he]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (G.cut_fixed p _ x)))
    (congrArg (fun z : Dart V => z.2) (G.cut_fixed p _ x))

end Map

namespace Grammar.Mark.JoinMap
variable {H G : Map V} {cut : Dart V → Prop} {here there : Dart V → α}

variable {f : V → α} {peer : Dart V → Dart α}

/-- No uniqueness of labels or connectivity of the graph is required. -/
theorem actual (G : Map V) (p : V → I) (here : Dart V → α) :
    Restores (G.cut p) G (G.crosses p) here (here ∘ G.flip) where
  inside d h := by rw [G.cut_flip,ite_eq_right h]
  outside d := (G.crosses_flip p d).mpr
  peer _ _ := rfl

end Grammar.Mark.JoinMap
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

/-! Use the original port numbers on each panel. The public multiset
is the sum of the reports at the keys. Restoring those ports leaves
the induced map at every key exactly as it was before the join. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Function
open scoped Classical
open Map (embedDart)

variable {I α : Type} {V : I → Type}

def pieces (H : ∀ i, Map (V i)) : Map (Sigma V) where
  flip d := embedDart d.1.1 ((H d.1.1).flip (d.1.2,d.2))
  involutive := by
    rintro ⟨⟨i,v⟩,p⟩
    exact congrArg (embedDart i) ((H i).flip_flip (v,p))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! A local test can compare the two endpoint labels and port numbers.
It cannot yet compare the vertices. When a marked port has its own label
and port at the other end, mark both ends as stubs at once. Their local
tests are unchanged, and injectivity obtained after the join forces the
two vertices to have been equal all along. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Function
open scoped Classical
variable {V α A : Type} {H H' G : Map V} {f : V → α} {mark : Dart α → Prop}
    {here there : Dart V → A}

structure Synchronized (H H' : Map V) (f : V → α) (mark : Dart α → Prop) : Prop where
  fixed (d : Dart V) : mark (onDart f d) → H'.flip d = d
  inside (d : Dart V) : ¬ mark (onDart f d) → H'.flip d = H.flip d
  onDart_eq (d : Dart V) : onDart f (H'.flip d) = onDart f (H.flip d)

theorem synchronize (H : Map V) (f : V → α) (mark : Dart α → Prop)
    (self : ∀ d, mark (onDart f d) → onDart f (H.flip d) = onDart f d) :
    ∃ H' : Map V, Synchronized H H' f mark := by
  let flip (d : Dart V) := if mark (onDart f d) then d else H.flip d
  have fixed (d : Dart V) (h : mark (onDart f d)) : flip d = d := ite_eq_left h
  have inside (d : Dart V) (h : ¬ mark (onDart f d)) : flip d = H.flip d := ite_eq_right h
  have inv : Involutive flip := by
    intro d
    by_cases m : mark (onDart f d)
    · rw [fixed d m,fixed d m]
    have n : ¬ mark (onDart f (H.flip d)) := by
      intro h
      have e := self (H.flip d) h
      rw [H.flip_flip] at e
      exact m (e.symm ▸ h)
    rw [inside d m,inside _ n,H.flip_flip]
  refine ⟨⟨flip,inv⟩, fixed, inside, fun d => ?_⟩
  change onDart f (flip d) = _
  by_cases m : mark (onDart f d)
  · rw [fixed d m,self d m]
  · rw [inside d m]

theorem Synchronized.restore [Finite V] (h : Synchronized H H' f mark)
    (ok : InBal (reports (mark ∘ onDart f) here there)) :
    ∃ G : Map V, Restores H G (mark ∘ onDart f) here there := by
  obtain ⟨G,g⟩ := JoinMap.restore (H := H') h.fixed ok
  exact ⟨G,fun d m => (g.inside d m).trans (h.inside d m),g.outside,g.peer⟩

theorem restore_local [Finite V] (H : Map V) (f : V → α) (mark : Dart α → Prop)
    (self : ∀ d, mark (onDart f d) → onDart f (H.flip d) = onDart f d)
    (ok : InBal (reports (mark ∘ onDart f) here there)) :
    ∃ G : Map V, Restores H G (mark ∘ onDart f) here there := by
  obtain ⟨H',h⟩ := synchronize H f mark self
  exact h.restore ok

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! On a set of vertices, every asymmetric socket must meet its reverse
inside the set. A symmetric socket can always be made a stub. With at
most one marked vertex, the resulting panel has one vertex per terminal. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open scoped Classical

variable {V K : Type}

/-- No closure condition is needed on the symmetric sockets. -/
theorem stub_match (G : Map V) (a : Dart V → Socket K)
    (ok : ∀ d, a (G.flip d) = (a d).swap ∨ a d = (a d).swap) :
    ∃ H : Map V, H.Match a := by
  let flip (d : Dart V) := if a d = (a d).swap then d else G.flip d
  have inv : Function.Involutive flip := by
    intro d
    by_cases h : a d = (a d).swap
    · have e : flip d = d := ite_eq_left h
      exact (congrArg flip e).trans e
    have e := (ok d).resolve_right h
    have h' : a (G.flip d) ≠ (a (G.flip d)).swap := by
      rw [e,Prod.swap_swap]
      exact Ne.symm h
    rw [show flip d = G.flip d from ite_eq_right h,
        show flip (G.flip d) = G.flip (G.flip d) from ite_eq_right h',G.flip_flip]
  refine ⟨⟨flip,inv⟩,fun d => ?_⟩
  change a (flip d) = _
  unfold flip
  split
  · assumption
  · exact (ok d).resolve_right (by assumption)

variable {s : Scale} (B : RingHost.Bus s) (G : Map V) (f : V → B.kit.R) (Z : V → Prop)

def Closed : Prop :=
  ∀ d : Dart V, Z d.1 →
    (B.Fits (onDart f d) (onDart f (G.flip d)) ∧ Z (G.flip d).1) ∨
    B.Fits (onDart f d) (onDart f d)

variable [Finite V]

theorem panel_size (hz : ∃ v, Z v)
    (unique : ∀ v w, Z v → Z w → B.marked (f v) = true → B.marked (f w) = true → v = w)
    (ok : Closed B G f Z) :
    (∃ v, Z v ∧ B.marked (f v) = true) ∧ (RingHost.arity s) ≤ Nat.card (Subtype Z) := by
  let a : Subtype Z → B.kit.R := fun v => f v.val
  have good : ∃ H : Map (Subtype Z), H.Match (onPorts B.kit.sock a) := by
    apply stub_match (G.induce Z)
    intro d
    rcases ok (d.1.val,d.2) d.1.prop with ⟨pair,h⟩ | h
    · left
      rw [G.induce_flip_of_pos _ _ h]
      exact pair
    · exact .inr h
  obtain ⟨H,hm⟩ := good
  have one : B.kit.roots (Multiset.tab a) ≤ 1 := by
    rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton]
    refine ⟨fun v w => Subtype.ext (Subtype.ext (unique _ _ v.val.prop w.val.prop ?_ ?_))⟩
    · exact (B.marked_iff _).mpr v.prop
    · exact (B.marked_iff _).mpr w.prop
  obtain ⟨v,hv⟩ := hz
  have hp := (B.kit.toKnit.sound ⟨⟨v,hv⟩⟩ H a hm one).2
  have big := Nat.card_le_card_of_injective _ hp.root_injective
  rw [Nat.card_fin] at big
  exact ⟨⟨(hp.root B.root).val,(hp.root B.root).prop,
    (B.marked_iff _).mpr (hp.terminal_root B.root)⟩,big⟩

set_option exponentiation.threshold 1000 in
theorem meso_lt_arity (s : Scale) : s.mesoSize < (RingHost.arity s) := by
  have h : s.mesoSize < s.n :=
    s.B_strictMono (Nat.pow_lt_pow_right (by decide : 1 < 10) (by decide : 950 < 1000))
  exact h.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (Nat.le_add_left _ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end
