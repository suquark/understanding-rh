-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Regroup.Tiles
public import RH.Tensor.Regroup.Maps
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Simulation.RingWeave

/-! A private station rank cannot occur only on hidden vertices.
If it did, the vertices with that rank, file and key would have
all their asymmetric sockets matched internally but no terminal 0. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Switch
variable {s : Scale} {B : RingHost.Bus s} {V : Type} {c : Code B}

def markedPort (d : Dart (Alphabet B)) : Prop := d.1.crosses d.2

variable (G : Map V) (f : V → Alphabet B)
    (ok : ∀ v, Alphabet.Test c (G.env f v))

include ok in
theorem marked_eq (d : Dart V) (hd : markedPort (onDart f d)) :
    onDart f (G.flip d) = onDart f d := by
  have hn : (f d.1).Near d.2 (f (G.flip d).1) (G.flip d).2 :=
    (ok d.1).2.2.2 d.2
  obtain ⟨r,hr⟩ := hd
  change (f d.1).note.2 d.2 = Sum.inr r at hr
  have e := hn.2.2
  rw [hr] at e
  exact e.1

include ok in
theorem unmarked_link (d : Dart V) (hd : ¬ (f d.1).crosses d.2) :
    (f d.1).Linked d.2 (f (G.flip d).1) (G.flip d).2 := by
  have hn : (f d.1).Near d.2 (f (G.flip d).1) (G.flip d).2 :=
    (ok d.1).2.2.2 d.2
  have e := hn.2.2
  cases h : (f d.1).note.2 d.2 with
  | inl _ => rw [h] at e; exact e.2
  | inr _ => exact (hd ⟨_,h⟩).elim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! Public rows emit all four pairs, including unused self-pairs.
At an undisplayed vertex insert four self-pairs temporarily. Cancelling
all unused pairs then leaves precisely the reports of the cut darts.
Neither cancellation assumes distinct records. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Switch
open scoped Classical
variable {V A : Type}

theorem cancel_self [Finite V] (keep : V → Prop) (a : V → Socket A)
    (self : ∀ v, ¬keep v → (a v).swap = a v) :
    InBal (Multiset.tab a) ↔ InBal (Multiset.tab fun v : Subtype keep => a v.val) := by
  let other := fun v => ¬ keep v
  have split (b : Multiset V) : b.filter keep + b.filter other = b := by
    induction b using Multiset.induction_on with
    | empty => simp
    | cons v b ih => by_cases h : keep v <;> simp [other,h,ih]
  have sum := congrArg (Multiset.map a) (split (Multiset.tab id))
  rw [Multiset.map_add,Multiset.filter_tab,Multiset.filter_tab,Multiset.map_tab,
    Multiset.map_tab,Multiset.map_tab] at sum
  have same : InBal (Multiset.tab fun v : Subtype other => a v.val) := by
    rw [InBal,Multiset.map_tab]
    exact congrArg Multiset.tab (funext fun v => self v.val v.prop)
  change Multiset.tab (fun v : Subtype keep => a v.val) +
    Multiset.tab (fun v : Subtype other => a v.val) = Multiset.tab a at sum
  rw [← sum,InBal,Multiset.map_add,same,add_left_inj,InBal]

theorem some_tab [Finite V] (m : V → Option A) :
    (Multiset.tab m).filterMap id =
      Multiset.tab (fun v : {v // (m v).isSome} => (m v.val).get v.prop) := by
  have eq (b : Multiset (Option A)) :
      (b.filterMap id).map some = b.filter (fun u => u.isSome) := by
    induction b using Multiset.induction_on with
    | empty => simp
    | cons u b ih => cases u <;> simp [ih]
  apply Multiset.map_injective (f := some) (fun _ _ h => Option.some.inj h)
  rw [eq,Multiset.map_tab,Multiset.filter_tab]
  simp

variable {s : Scale} {B : RingHost.Bus s} (f : V → Alphabet B) (m : V → Option (Display B))

def dummy (d : Dart (Alphabet B)) : Token B :=
  ((d.1.tile,d.2),fun _ => ((RingHost.origin s),0),fun _ => 0)

def sent (d : Dart V) : Token B :=
  (m d.1).elim (dummy (onDart f d)) (fun u => u.here d.2)

def got (d : Dart V) : Token B :=
  (m d.1).elim (dummy (onDart f d)) (fun u => u.there d.2)

theorem sent_eq (d : Dart V) {u : Display B} (e : m d.1 = some u) :
    sent f m d = u.here d.2 := by rw [sent,e]; rfl

theorem got_eq (d : Dart V) {u : Display B} (e : m d.1 = some u) :
    got f m d = u.there d.2 := by rw [got,e]; rfl

theorem unused_eq {u : Display B} (h : u.Printed) (i : Port) (hi : ¬u.row.crosses i) :
    u.there i = u.here i := by
  obtain ⟨t,e⟩ := h.unused i hi
  have inc : u.row.incoming i = u.selfPath := by
    unfold Alphabet.incoming
    split
    · exact (hi ⟨_,by assumption⟩).elim
    · rfl
  rw [Display.there,t,e,inc]
  rfl

variable [Finite V]

theorem display_ports :
    ((Multiset.tab m).filterMap id).bind (fun u =>
      Multiset.tab (fun i => (u.here i,u.there i))) =
    Multiset.tab (fun d : {d : Dart V // (m d.1).isSome} =>
      (sent f m d.val,got f m d.val)) := by
  let W := {v : V // (m v).isSome}
  let e : Dart W ≃ {d : Dart V // (m d.1).isSome} :=
    { toFun d := ⟨(d.1.val,d.2),d.1.prop⟩
      invFun d := (⟨d.val.1,d.prop⟩,d.val.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [some_tab,← Multiset.tab_reindex e]
  let a (v : W) := (m v.val).get v.prop
  change sockets (fun u : Display B => fun i => (u.here i,u.there i)) (Multiset.tab a) = _
  rw [sockets_tab]
  apply congrArg Multiset.tab
  funext d
  have he : m (e d).val.1 = some (a d.1) := (Option.some_get _).symm
  rw [sent_eq f m _ he,got_eq f m _ he]
  rfl

variable (row : ∀ v, ∀ u ∈ m v, u.row = f v)
    (vis : ∀ v, (f v).visible → ∃ u, m v = some u)
    (printed : ∀ v, ∀ u ∈ m v, u.Printed)

include row printed in
theorem printed_balance :
    InBal (((Multiset.tab m).filterMap id).bind (fun u =>
      Multiset.tab (fun i => (u.here i,u.there i)))) ↔
    InBal (reports (markedPort ∘ onDart f) (sent f m) (got f m)) := by
  let a (d : Dart V) := (sent f m d,got f m d)
  have missing (d : Dart V) (h : ¬ (m d.1).isSome) : (a d).swap = a d := by
    cases e : m d.1 with
    | none => simp [a,sent,got,e]
    | some u => exact (h (by simp [e])).elim
  have extra (d : Dart V) (h : ¬ markedPort (onDart f d)) : (a d).swap = a d := by
    cases e : m d.1 with
    | none => exact missing d (by simp [e])
    | some u =>
      have no : ¬u.row.crosses d.2 := by rw [row _ _ e]; exact h
      simp only [a,sent_eq f m d e,got_eq f m d e,unused_eq (printed _ _ e) _ no]
      rfl
  rw [display_ports f m]
  exact (cancel_self (fun d : Dart V => (m d.1).isSome) a missing).symm.trans
    (cancel_self (markedPort ∘ onDart f) a extra)

omit [Finite V] in
include row vis printed in
theorem cut_tokens (d : Dart V) (hd : markedPort (onDart f d)) :
    ∃ u, m d.1 = some u ∧ u.row = f d.1 ∧ u.Printed ∧ u.row.crosses d.2 ∧
      sent f m d = u.here d.2 ∧ got f m d = u.there d.2 := by
  obtain ⟨u,e⟩ := vis d.1 (.inr (.inr ⟨d.2,hd⟩))
  exact ⟨u,e,row _ _ e,printed _ _ e,(by rw [row _ _ e]; exact hd),
    sent_eq f m d e,got_eq f m d e⟩

theorem physical_of_match {u w : Display B} {i j : Port} (h : u.Printed)
    (hi : u.row.crosses i) (e : w.here j = u.there i) :
    Physical (B:=B) u.site (u.row.tile,i) w.site (w.row.tile,j) ∧ w.part ≠ u.part := by
  have peer : (w.row.tile,j) = u.peer i := congrArg Prod.fst e
  have site : w.site = u.other i 0 :=
    congrArg (fun z : Token B => (z.2.1 0).1) e
  have part : w.part = (u.there i).2.1 (Fin.last (count s)) :=
    congrArg (fun z : Token B => z.2.1 (Fin.last (count s))) e
  rw [peer,site,part]
  exact h.used i hi

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! On the original map, every nonempty intersection of a station
and a small part has a station-internal edge leaving the part. If
all these edges stayed inside, turning the cable slots into stubs
would produce a full panel in fewer vertices than its arity. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
variable {s : Scale} {V I : Type} [Finite V] (B : RingHost.Bus s) (G : Map V)
    (f : V → B.Record) (p : V → I)

def UniqueRoots : Prop := ∀ v w, (f v).1.1 = (f w).1.1 →
  B.marked (f v).2 = true → B.marked (f w).2 = true → v = w

theorem unique_inputs {x : s.Input} (woven : B.Woven G f)
    (inputs : B.Inputs x (Multiset.tab f)) : UniqueRoots B f := by
  let S : RingHost.Bus.Snapshot B x := ⟨V,G,f,woven,inputs⟩
  intro v w eq hv hw
  obtain ⟨r,_,_,u⟩ := S.rooted (f v).1.1
  have a := u ⟨v,rfl⟩ ((B.marked_iff _).mp hv)
  have b := u ⟨w,eq.symm⟩ ((B.marked_iff _).mp hw)
  exact congrArg Subtype.val (a.trans b.symm)

theorem cross_internal (woven : B.Woven G f)
    (size : ∀ i, Nat.card {w // p w = i} ≤ s.mesoSize)
    (unique : UniqueRoots B f) (v : V) :
    ∃ d : Dart V, p d.1 = p v ∧ (f d.1).1.1 = (f v).1.1 ∧ G.crosses p d ∧
      B.Internal (B.forget (onDart f d)) (B.forget (onDart f (G.flip d))) := by
  let Z (w : V) := p w = p v ∧ (f w).1.1 = (f v).1.1
  have small : Nat.card (Subtype Z) ≤ s.mesoSize := by
    let g (w : Subtype Z) : {w // p w = p v} := ⟨w.val,w.prop.1⟩
    exact (Nat.card_le_card_of_injective g (fun _ _ e =>
      Subtype.ext (congrArg (fun z : {w // p w = p v} => z.val) e))).trans (size (p v))
  by_contra h
  have closed : Closed B G (Prod.snd ∘ f) Z := by
    intro d hd
    rcases RingHost.Bus.linked woven d with ⟨inner,head⟩ | ⟨_,bridge,_⟩
    · have e : p d.1 = p (G.flip d).1 := by
        by_contra ne
        exact h ⟨d,hd.1,hd.2,ne,inner⟩
      exact .inl ⟨inner.2,e.symm.trans hd.1,(congrArg Prod.fst head).trans hd.2⟩
    · exact .inr bridge.2.2
  have lower := (panel_size B G (Prod.snd ∘ f) Z ⟨v,rfl,rfl⟩
    (fun u w hu hw => unique u w (hu.2.trans hw.2.symm)) closed).2
  exact (meso_lt_arity s).not_ge (lower.trans small)

theorem cross_inputs {x : s.Input} (woven : B.Woven G f)
    (size : ∀ i, Nat.card {w // p w = i} ≤ s.mesoSize)
    (inputs : B.Inputs x (Multiset.tab f)) (v : V) :
    ∃ d : Dart V, p d.1 = p v ∧ (f d.1).1.1 = (f v).1.1 ∧ G.crosses p d ∧
      B.Internal (B.forget (onDart f d)) (B.forget (onDart f (G.flip d))) :=
  cross_internal B G f p woven size (unique_inputs B G f woven inputs) v

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! Reading the part at a displayed end suffices. No part name is
needed for the dummy tokens of undisplayed vertices. In the reverse
direction the original map supplies the pairing, even if different
vertices report identical tokens. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
open Switch
variable {V I A : Type} {H G : Map V} {cut : Dart V → Prop} {a b : Dart V → A}

theorem Restores.crosses_eq (h : Restores H G cut a b) (p : V → I)
    (kept : ∀ d, p (H.flip d).1 = p d.1)
    (moved : ∀ d, cut d → p (G.flip d).1 ≠ p d.1) :
    G.crosses p = cut := by
  funext d
  apply propext
  by_cases m : cut d
  · exact iff_of_true (Ne.symm (moved d m)) m
  · exact iff_of_false (fun x => x (by rw [h.inside d m,kept])) m

theorem Restores.recovers_marked (h : Restores H G cut a b) (p : V → I)
    (kept : ∀ d, p (H.flip d).1 = p d.1)
    (fixed : ∀ d, cut d → H.flip d = d)
    (moved : ∀ d, cut d → p (G.flip d).1 ≠ p d.1) :
    G.cut p = H ∧ G.crosses p = cut := by
  have eq := h.crosses_eq p kept moved
  refine ⟨?_,eq⟩
  apply Map.ext
  funext d
  rw [G.cut_flip,eq]
  split
  · exact (fixed d (by assumption)).symm
  · exact h.inside d (by assumption)

variable {s : Scale} {B : RingHost.Bus s} (f : V → Alphabet B) (m : V → Option (Display B))
    (row : ∀ v, ∀ u ∈ m v, u.row = f v)
    (vis : ∀ v, (f v).visible → ∃ u, m v = some u)
    (printed : ∀ v, ∀ u ∈ m v, u.Printed)

include row vis printed in
theorem different (h : Restores H G (markedPort ∘ onDart f) (sent f m) (got f m))
    (p : V → Full s) (owner : ∀ v, ∀ u ∈ m v, u.part = p v)
    (d : Dart V) (hd : markedPort (onDart f d)) : p (G.flip d).1 ≠ p d.1 := by
  obtain ⟨u,hu,_,hp,hi,_,tu⟩ := cut_tokens f m row vis printed d hd
  obtain ⟨w,hw,_,_,_,tw,_⟩ := cut_tokens f m row vis printed _ (h.outside d hd)
  rw [← owner _ _ hw,← owner _ _ hu]
  exact (physical_of_match hp hi (tw.symm.trans ((h.peer d hd).trans tu))).2

variable [Finite V]

include row vis printed in
theorem balance_of_real (G : Map V) (p : V → I)
    (mark : G.crosses p = markedPort ∘ onDart f)
    (pair : ∀ d, G.crosses p d → ∀ u ∈ m d.1, ∀ w ∈ m (G.flip d).1,
      u.there d.2 = w.here (G.flip d).2) :
    InBal (((Multiset.tab m).filterMap id).bind (fun u =>
      Multiset.tab (fun i => (u.here i,u.there i)))) := by
  apply (printed_balance f m row printed).mpr
  rw [← mark]
  suffices h : Restores (G.cut p) G (G.crosses p) (sent f m) (got f m) from h.balanced
  have real := actual G p (sent f m)
  refine ⟨real.inside,real.outside,fun d hd => ?_⟩
  obtain ⟨u,hu,_,_,_,_,tu⟩ := cut_tokens f m row vis printed d
    (show (markedPort ∘ onDart f) d by rw [← mark]; exact hd)
  obtain ⟨w,hw,_,_,_,tw,_⟩ := cut_tokens f m row vis printed (G.flip d)
    (show (markedPort ∘ onDart f) (G.flip d) by rw [← mark]; exact real.outside d hd)
  exact tw.trans ((pair d hd u hu w hw).symm.trans tu.symm)

theorem injective_of_inputs (B : RingHost.Bus s) (G : Map V) (r : V → B.Record) {x : s.Input}
    (woven : B.Woven G r) (inputs : B.Inputs x (Multiset.tab r)) :
    Function.Injective r := by
  let S : RingHost.Bus.Snapshot B x := ⟨V,G,r,woven,inputs⟩
  obtain ⟨t⟩ := RingHost.Bus.Run.exists_run S.deal
  change Function.Injective S.f
  apply Multiset.nodup_tab.mp
  rw [← S.deal_records,← t.tab_f]
  exact Multiset.nodup_tab.mpr t.inj

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end
