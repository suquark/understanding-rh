module
public import RH.Tensor.Regroup.Assembly
public import RH.Tensor.Regroup.Wiring
public import RH.Tensor.Regroup.Maps
public import RH.Tensor.Regroup.Tiles

/-! Recover the map from the displayed pairs and the private tests.
The old record may depend on both the part and the private letter.
Only injectivity of this combined record is used when cutting back. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
open JoinMap
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {c : Code B} {x : s.Input}
    {H G : Map V} {f : V → Alphabet B} {p : V → Full s} {m : V → Option (Display B)}
    (h : Assembled c x H f p m)

include h

theorem restore :
    ∃ G : Map V, Restores H G (markedPort ∘ onDart f) (sent f m) (got f m) ∧
      G.crosses p = markedPort ∘ onDart f := by
  have pr : ∀ v, ∀ u ∈ m v, u.Printed := fun _ _ e => h.member e
  obtain ⟨G,g⟩ := restore_local H f markedPort (marked_eq H f h.loc)
    ((printed_balance f m h.row pr).mp h.pub.cuts)
  exact ⟨G,g,g.crosses_eq p h.same (different f m h.row h.vis pr g p h.owner)⟩

variable (g : Restores H G (markedPort ∘ onDart f) (sent f m) (got f m))
include g

theorem cross_pair (d : Dart V) (hd : (f d.1).crosses d.2) :
    ∃ u w, m d.1 = some u ∧ m (G.flip d).1 = some w ∧ u.there d.2 = w.here (G.flip d).2 := by
  obtain ⟨u,hu⟩ := h.vis d.1 (.inr (.inr ⟨_,hd⟩))
  obtain ⟨w,hw⟩ := h.vis (G.flip d).1 (.inr (.inr ⟨_,g.outside d hd⟩))
  exact ⟨u,w,hu,hw,(got_eq f m d hu).symm.trans
    ((g.peer d hd).symm.trans (sent_eq f m (G.flip d) hw))⟩

theorem cross_physical (d : Dart V) (hd : (f d.1).crosses d.2) :
    Physical (B:=B) (station (allRows m) (p d.1) (f d.1)) ((f d.1).tile,d.2)
      (station (allRows m) (p (G.flip d).1) (f (G.flip d).1))
      ((f (G.flip d).1).tile,(G.flip d).2) := by
  obtain ⟨u,w,hu,hw,eq⟩ := h.cross_pair g d hd
  have hi : u.row.crosses d.2 := by rw [h.row _ _ hu]; exact hd
  rw [h.at_site hu,h.at_site hw,← h.row _ _ hu,← h.row _ _ hw]
  exact (physical_of_match (h.member hu) hi eq.symm).1

theorem uncut_near (d : Dart V) (hd : ¬ (f d.1).crosses d.2) :
    (f d.1).Near d.2 (f (G.flip d).1) (G.flip d).2 ∧ p (G.flip d).1 = p d.1 := by
  rw [g.inside d hd]
  exact ⟨(h.loc d.1).2.2.2 d.2,h.same d⟩

theorem uncut_link (d : Dart V) (hd : ¬ (f d.1).crosses d.2) :
    (f d.1).Linked d.2 (f (G.flip d).1) (G.flip d).2 := by
  rw [g.inside d hd]
  exact unmarked_link H f h.loc d hd

theorem cut_of_injective {α : Type} (r : Full s → Alphabet B → α)
    (inj : Function.Injective (fun v => r (p v) (f v))) : G.cut p = H := by
  have fixed (d : Dart V) (hd : markedPort (onDart f d)) : H.flip d = d := by
    have e := marked_eq H f h.loc d hd
    have first : f (H.flip d).1 = f d.1 := congrArg Prod.fst e
    refine Prod.ext (inj ?_) (congrArg (fun z : Dart (Alphabet B) => z.2) e)
    exact congrArg₂ r (h.same d) first
  exact (g.recovers_marked p h.same fixed
    (different f m h.row h.vis (fun _ _ e => h.member e) g p h.owner)).1

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
end
end

/-! A family of maps on the fibres of p is equivalent to one map
preserving p. The vertex set V and the four original port numbers are
unchanged. Empty fibres require no choice of a basepoint. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
variable {V I α : Type} (p : V → I) (W : ∀ i, Map {v // p v = i})

def collect : Map V :=
  (pieces W).rename (Equiv.sigmaFiberEquiv p)

theorem collect_flip (i : I) (d : Dart {v // p v = i}) :
    (collect p W).flip (onDart Subtype.val d) = onDart Subtype.val ((W i).flip d) := by
  obtain ⟨⟨v,rfl⟩,j⟩ := d
  rfl

theorem collect_same (d : Dart V) : p ((collect p W).flip d).1 = p d.1 :=
  ((W (p d.1)).flip (⟨d.1,rfl⟩,d.2)).1.prop

theorem collect_induce (i : I) : (collect p W).induce (p · = i) = W i := by
  apply Map.ext
  funext d
  have e : (collect p W).flip (d.1.val,d.2) = onDart Subtype.val ((W i).flip d) :=
    collect_flip p W i d
  rw [(collect p W).induce_flip_of_pos _ _ ((collect_same p W _).trans d.1.prop)]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun z : Dart V => z.2) e)

variable {H G : Map V}

theorem induce_env (same : ∀ d, p (H.flip d).1 = p d.1)
    (f : V → α) (i : I) (v : {v // p v = i}) :
    (H.induce (p · = i)).env (f ∘ Subtype.val) v = H.env f v.val := by
  refine Env.ext rfl (funext fun j => ?_)
  change onDart (f ∘ Subtype.val) ((H.induce (p · = i)).flip (v,j)) = _
  rw [H.induce_flip_of_pos _ _ ((same _).trans v.prop)]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.JoinMap
end
end

/-! Recover the private map on the original vertex enumeration.
Only occupied parts assert a root. For an empty part there are no
ports, so the identity is its only map. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel JoinMap
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] (c : Code B)
local notation "U" => privateTable c

abbrev GroupPart (r : V → (U).R) (H : Map V) : Prop :=
  Witness.Input s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c) H (pull c ∘ r) ∧
    Witness.Related s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
      (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
      H (pull c ∘ r) r

theorem group_part (r : V → (U).R) (ne : Nonempty V) (checked : GroupChecked c r) :
    ∃! H : Map V, GroupPart c r H :=
  Witness.recover s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
    (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
    r ne (fun _ h => Alphabet.same_dir h) checked

structure GroupMaps (p : V → Full s) (r : V → (U).R) (H : Map V) : Prop where
  same (d : Dart V) : p (H.flip d).1 = p d.1
  part (κ : Full s) : Nonempty {v // p v = κ} →
    GroupPart c (r ∘ Subtype.val) (H.induce (p · = κ))

theorem groups (p : V → Full s) (r : V → (U).R)
    (checked : ∀ κ, GroupChecked c (fun v : {v // p v = κ} => r v.val)) :
    ∃ H : Map V, GroupMaps c p r H := by
  have each (κ : Full s) : ∃ W : Map {v // p v = κ},
      Nonempty {v // p v = κ} → GroupPart c (r ∘ Subtype.val) W := by
    by_cases ne : Nonempty {v // p v = κ}
    · obtain ⟨W,hW,_⟩ := group_part c _ ne (checked κ)
      exact ⟨W,fun _ => hW⟩
    · exact ⟨⟨id,fun _ => rfl⟩,fun e => (ne e).elim⟩
  choose W hW using each
  refine ⟨collect p W,collect_same p W,fun κ ne => ?_⟩
  rw [collect_induce]
  exact hW κ ne

namespace GroupMaps
variable {c} {p : V → Full s} {r : V → (privateTable c).R} {H : Map V} (h : GroupMaps c p r H)

include h

theorem loc (v : V) : Alphabet.Test c (H.env (pull c ∘ r) v) := by
  let w : {w // p w = p v} := ⟨v,rfl⟩
  obtain ⟨_,_,_,_,_,ok,_⟩ := (h.part (p v) ⟨w⟩).1
  rw [← induce_env p h.same (pull c ∘ r) (p v) w]
  exact ok w

theorem group (v w : V) (eq : p v = p w) :
    (pull c (r v)).key = (pull c (r w)).key := by
  let a : {z // p z = p w} := ⟨v,eq⟩
  exact (input_facts c _ _ (h.part (p w) ⟨a⟩).1).key a ⟨w,rfl⟩

theorem assembled {x : s.Input} {m : V → Option (Display B)}
    (pub : Public x (allRows m))
    (row : ∀ v, ∀ u ∈ m v, u.row = pull c (r v))
    (owner : ∀ v, ∀ u ∈ m v, u.part = p v)
    (vis : ∀ v, (pull c (r v)).visible → ∃ u, m v = some u) :
    Assembled c x H (pull c ∘ r) p m :=
  ⟨pub,h.loc,row,owner,vis,h.same,h.group⟩

end GroupMaps

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Pair public rows with the private occurrences that emit a letter.
The pairing may be chosen before any labels have been proved injective.
Only the full multiset of displayed rows, not their order, is prescribed. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] (c : Code B)
local notation "U" => privateTable c

structure Displays (p : V → Full s) (r : V → (U).R)
    (M : Multiset (Display B)) (m : V → Option (Display B)) : Prop where
  eq : allRows m = M
  posted (v : V) (u : Display B) : m v = some u → tag c (r v) = {some u.letter}
  silent (v : V) : m v = none → tag c (r v) = 0
  owner (v : V) (u : Display B) : u ∈ m v → u.part = p v

namespace Displays
variable {c} {p : V → Full s} {r : V → (privateTable c).R}
    {M : Multiset (Display B)} {m : V → Option (Display B)} (h : Displays c p r M m)
include h

theorem letter (v : V) (u : Display B) (e : m v = some u) : u.letter = read c (r v) := by
  have hu : some u.letter ∈ tag c (r v) := by rw [h.posted v u e]; simp
  exact Option.some.inj ((mem_tag_iff c).mp hu).1

theorem row (v : V) (u : Display B) (e : u ∈ m v) : u.row = pull c (r v) :=
  congrArg Letter.row (h.letter v u e)

theorem vis (v : V) (a : (pull c (r v)).visible) : ∃ u, m v = some u := by
  cases e : m v with
  | none =>
    have hu : some (read c (r v)) ∈ tag c (r v) := (mem_tag_iff c).mpr ⟨rfl,.inl a⟩
    rw [h.silent v e] at hu
    exact (Multiset.notMem_zero _ hu).elim
  | some u => exact ⟨u,rfl⟩

theorem assembled {H : Map V} {x : s.Input} (g : GroupMaps c p r H) (pub : Public x M) :
    Assembled c x H (pull c ∘ r) p m :=
  g.assembled (h.eq.symm ▸ pub) h.row h.owner h.vis

end Displays

private def emits (q : (U).R) := (pull c q).visible ∨ ∃ y, read c q = .inr y

private theorem emit_eq (q : (U).R) :
    tag c q = if emits c q then {some (read c q)} else 0 := by
  unfold tag emits pull
  cases read c q with
  | inl a => by_cases ha : a.visible <;> simp [ha,Letter.display,Letter.row,JoinPanel.Witness.project]
  | inr y => simp [Letter.display]

private theorem emitted (r : V → (U).R) :
    (Multiset.tab r).bind (tag c) =
      Multiset.tab (fun v : {v // emits c (r v)} => some (read c (r v.val))) := by
  have h (b : Multiset (U).R) :
      b.bind (tag c) = (b.filter (emits c)).map (fun q => some (read c q)) := by
    induction b using Multiset.induction_on with
    | empty => simp
    | cons q b ih =>
      rw [Multiset.cons_bind,ih,emit_eq]
      by_cases e : emits c q <;> simp [e]
  rw [h,Multiset.filter_tab,Multiset.map_tab]

theorem align_displays (p : V → Full s) (r : V → (U).R) (M : Multiset (Display B))
    (hit : ∀ κ, (Multiset.tab (fun v : {v // p v = κ} => r v.val)).bind (tag c) =
      (Jobs.fiber Display.part M κ).map (fun u => some u.letter)) :
    ∃ m, Displays c p r M m := by
  let J (κ : Full s) := {v : {v // p v = κ} // emits c (r v.val)}
  have each (κ : Full s) : ∃ u : J κ → Display B,
      Multiset.tab u = Jobs.fiber Display.part M κ ∧
      ∀ v, (u v).letter = read c (r v.val.val) := by
    have e := (hit κ).symm.trans (emitted c _)
    obtain ⟨u,hu,he⟩ := Multiset.exists_tab_of_map_eq e
    exact ⟨u,hu,fun v => Option.some.inj (he v)⟩
  choose u rows letters using each
  let K := {v // emits c (r v)}
  let g (v : K) := u (p v.val) ⟨⟨v.val,rfl⟩,v.prop⟩
  have owner (v : K) : (g v).part = p v.val := by
    have e : g v ∈ Jobs.fiber Display.part M (p v.val) := by
      rw [← rows]
      exact Multiset.mem_tab.mpr ⟨⟨⟨v.val,rfl⟩,v.prop⟩,rfl⟩
    exact ((Jobs.mem_fiber _).mp e).2
  have total : Multiset.tab g = M := by
    apply Jobs.fiber_injective Display.part
    funext κ
    rw [← rows]
    simp only [Jobs.fiber,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Multiset.filter_tab]
    let e : {v : K // (g v).part = κ} ≃ J κ :=
      { toFun v := ⟨⟨v.val.val,(owner v.val).symm.trans v.prop⟩,v.val.prop⟩
        invFun v := ⟨⟨v.val.val,v.prop⟩,(owner _).trans v.val.prop⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    refine Multiset.tab_eq_iff.mpr ⟨e,?_⟩
    rintro ⟨⟨v,hv⟩,hp⟩
    have he : p v = κ := (owner ⟨v,hv⟩).symm.trans hp
    subst he
    rfl
  let m (v : V) : Option (Display B) := if h : emits c (r v) then some (g ⟨v,h⟩) else none
  have at_some (v) (w) (e : m v = some w) : ∃ h : emits c (r v), g ⟨v,h⟩ = w := by
    unfold m at e
    split at e
    · exact ⟨by assumption,Option.some.inj e⟩
    · contradiction
  refine ⟨m,?_,?_,?_,?_⟩
  · rw [allRows,JoinMap.some_tab,←total]
    have cond (v : V) : (m v).isSome ↔ emits c (r v) := by
      by_cases h : emits c (r v) <;> simp [m,h]
    refine Multiset.tab_eq_iff.mpr ⟨Equiv.subtypeEquivRight cond,fun v => ?_⟩
    apply Option.some.inj
    rw [Option.some_get]
    exact dite_eq_left ((cond _).mp v.prop)
  · intro v w e
    obtain ⟨hv,rfl⟩ := at_some v w e
    have he : (g ⟨v,hv⟩).letter = read c (r v) := letters _ ⟨⟨v,rfl⟩,hv⟩
    rw [he,emit_eq,ite_eq_left hv]
  · intro v e
    have hn : ¬ emits c (r v) := fun hv => by simp [m,hv] at e
    exact (emit_eq c _).trans (ite_eq_right hn)
  · intro v w e
    obtain ⟨hv,rfl⟩ := at_some v w e
    exact owner ⟨v,hv⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
