-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Regroup.Source
public import RH.Tensor.Regroup.Collect
public import RH.Tensor.Regroup.Splitting
public import RH.Tensor.Regroup.Root

/-! The exterior reports and the private configurations recover a
matching on the old table. The table may be numbered in advance, so two
proposals can be compared on exactly the same vertex set. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
  {t : B.Deal x} {G : Map V} {z : V → B.Record} {p : V → Full s}
  {m : V → Option (Display B)} (c : Code B)

structure Opening (x : s.Input) (w : Arrangement c) (G : Map V) (z : V → B.Record)
    (p : V → Full s) (r : V → (privateTable c).R) (m : V → Option (Display B)) : Prop where
  valid : Admissible c x w
  stamp_eq : ∀ v, stamp x (allRows m) (p v) (pull c (r v)) = z v
  inventory_eq : ∀ κ, byPart p r κ = inventory c w κ
  shown : Displays c p r w.1.val m
  parts : GroupMaps c p r (G.cut p)
  restored : Restored (G.cut p) G (pull c ∘ r) m

theorem open_rows (w : Arrangement c) (hw : Admissible c x w)
    (z : V → B.Record) (eq : assembledRows c x w = Multiset.tab z) :
    ∃ G : Map V, ∃ p r m, Opening c x w G z p r m := by
  obtain ⟨p,r,e,hi⟩ := present_rows c x w z eq
  have check (κ) := under_checked c hw.1 w.2 hw.2 κ
    (fun v : {v // p v = κ} => r v.val) (hi κ)
  obtain ⟨H,g⟩ := groups c p r check
  obtain ⟨m,d⟩ := align_displays c p r w.1.val (fun κ =>
    under_displays c w.2 hw.2 κ (fun v : {v // p v = κ} => r v.val) (hi κ))
  have a := d.assembled g hw.1
  obtain ⟨G,res,_⟩ := a.restore
  have hc := a.cut_stamp res
  exact ⟨G,p,r,m,hw,fun v => by rw [d.eq]; exact e v,hi,d,hc.symm ▸ g,hc.symm ▸ res⟩

namespace Opening
variable {c} {w : Arrangement c} {r : V → (privateTable c).R}
    (h : Opening c x w G z p r m)

include h in
theorem assembled : Assembled c x (G.cut p) (pull c ∘ r) p m :=
  h.shown.assembled h.parts h.valid.1

include h

theorem row_eq : (fun v => stamp x (allRows m) (p v) (pull c (r v))) = z :=
  funext h.stamp_eq

theorem woven : B.Woven G z := h.row_eq ▸ h.assembled.woven h.restored

theorem inputs : B.Inputs x (Multiset.tab z) := h.row_eq ▸ h.assembled.inputs

theorem at_site : pointOf (pull c ∘ r) p m = places z :=
  funext fun v => congrArg (fun d : B.Record => d.1.1) (h.stamp_eq v)

theorem at_tile (v) : (pull c (r v)).tile = (z v).2 := congrArg Prod.snd (h.stamp_eq v)

theorem at_name : originOf c (pull c ∘ r) p m = address c z :=
  by
    funext v
    change packed (pointOf (pull c ∘ r) p m v,c (pull c (r v)).tile) =
      packed (places z v,c (z v).2)
    rw [h.at_site,h.at_tile]

theorem pattern : Pattern c G z h.assembled.data p := by
  refine ⟨?_,fun v => ?_⟩
  · rw [←h.at_name,←h.at_site]
    exact h.assembled.restored_record h.restored
  · rw [←h.at_name]
    exact h.assembled.part_eq h.restored v

end Opening

theorem decode (x : s.Input) (w : Arrangement c) (hw : Admissible c x w) :
    ∃ S : RingHost.Bus.Snapshot B x, Multiset.tab S.f = assembledRows c x w := by
  obtain ⟨V,_,z,eq⟩ := Multiset.exists_tab (assembledRows c x w)
  obtain ⟨G,p,r,m,h⟩ := open_rows c w hw z eq.symm
  exact ⟨⟨V,G,z,h.woven,h.inputs⟩,eq⟩

theorem open_cover (q : Source t G z) {w : Arrangement c} (hw : Covers c x t w) :
    ∃ p r m, Opening c x w G z p r m := by
  obtain ⟨G',p,r,m,h⟩ := open_rows c w hw.1 z (hw.2.trans q.old.symm)
  exact ⟨p,r,m,q.unique G' h.woven ▸ h⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! With the old rows, part names and private table rows fixed, a
display has no remaining free field. The underlying input theorem
already supplies the injectivity needed for the station lists. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Opening
open Separator
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {G : Map V} {z : V → B.Record} {p : V → Full s}
    {m m' : V → Option (Display B)} {c : Code B} {w w' : Arrangement c}
    {r : V → (privateTable c).R}
    (h : Opening c x w G z p r m) (h' : Opening c x w' G z p r m')

section
variable {v : V} {u : Display B} (hu : m v = some u)
include h hu

theorem stations : u.stations.val = (h.assembled.data.sets v).card := by
  have e := (Assembled.sent_at hu).count h.assembled.pub.ranks
  rw [h.shown.owner v u hu] at e
  exact e

theorem bits : (u.bit,u.pin) =
    if B.marked (z v).2 then (z v).1.2 else (false,(0,false)) := by
  split
  next hm =>
    have he : u.record = z v := (h.assembled.stamp_eq hu
      (show B.marked (pull c (r v)).tile from (h.at_tile v).symm ▸ hm)).symm.trans (h.stamp_eq v)
    exact congrArg (fun t : B.Record => t.1.2) he
  next hm =>
    have hh : B.marked u.row.tile ≠ true := by rw [h.shown.row v u hu,h.at_tile v]; exact hm
    exact Prod.ext ((h.assembled.member hu).blank hh).1 ((h.assembled.member hu).blank hh).2

theorem actual_peer (i : Port) :
    let d := if p (G.flip (v,i)).1 ≠ p v then G.flip (v,i) else (v,i)
    (u.other i,u.peer i) = (h.assembled.trace d.1,((z d.1).2,d.2)) := by
  dsimp only
  split
  next hc =>
    have cross := (h.assembled.cross_iff h.restored v i).mpr hc
    obtain ⟨u',y,hu',hy,_,e⟩ := h.assembled.tokens h.restored (v,i) cross
    have he : u = u' := Option.some.inj (hu.symm.trans hu')
    subst u'
    refine Prod.ext (funext fun j => (h.assembled.opposite_track h.restored hu cross j).symm) ?_
    have eq : u.peer i = (y.row.tile,(G.flip (v,i)).2) := congrArg Prod.fst e
    rw [eq,h.shown.row _ _ hy,h.at_tile]
  next hc =>
    have quiet : ¬u.row.crosses i := by
      rw [h.shown.row v u hu]
      exact fun e => hc ((h.assembled.cross_iff h.restored v i).mp e)
    obtain ⟨same,own⟩ := (h.assembled.member hu).unused i quiet
    rw [same,own,h.shown.row v u hu,h.at_tile]
    exact Prod.ext (funext fun j => (h.assembled.track h.restored hu j).symm) rfl

end

include h h'

theorem same_data : h.assembled.data = h'.assembled.data := by
  apply h.assembled.restored_unique h.restored
  rw [h.at_name,h.at_site]
  exact h'.pattern.checked

theorem same_trace : h.assembled.trace = h'.assembled.trace := by
  unfold Assembled.trace
  rw [h.at_name,h'.at_name,h.same_data h']

theorem same_display {v : V} {u y : Display B} (hu : m v = some u) (hy : m' v = some y) :
    u = y := by
  have e : u.stations.val = y.stations.val := by rw [h.stations hu,h'.stations hy,h.same_data h']
  have ep (i : Port) : (u.other i,u.peer i) = (y.other i,y.peer i) := by
    rw [h.actual_peer hu i,h'.actual_peer hy i,h.same_trace h']
  refine Prod.ext ((h.shown.letter v u hu).trans (h'.shown.letter v y hy).symm) ?_
  refine Prod.ext (Fin.ext e) ?_
  refine Prod.ext (funext fun j => ?_) ?_
  · exact (h.assembled.track h.restored hu j).symm.trans
      ((congrFun (congrFun (h.same_trace h') v) j).trans (h'.assembled.track h'.restored hy j))
  · exact Prod.ext (funext fun i => (Prod.mk.inj (ep i)).1)
      (Prod.ext (funext fun i => (Prod.mk.inj (ep i)).2) ((h.bits hu).trans (h'.bits hy).symm))

theorem displays_unique : m = m' := by
  funext v
  cases hu : m v <;> cases hy : m' v
  · rfl
  · have e := (h.shown.silent v hu).symm.trans (h'.shown.posted v _ hy)
    simp at e
  · have e := (h'.shown.silent v hy).symm.trans (h.shown.posted v _ hu)
    simp at e
  · exact congrArg some (h.same_display h' hu hy)

theorem arrangement_unique : w = w' := by
  have me : w'.1.val = w.1.val := by rw [←h'.shown.eq,←h.shown.eq,h.displays_unique h']
  exact (h.shown.arrange h.valid.1 h.parts).unique ⟨rfl,h.valid,h.inventory_eq⟩
    ⟨me,h'.valid,h'.inventory_eq⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Opening
end
end

/-! Read the separator on the original numbered graph. Its partition
and all short packets are unique. The least crossing dart then fixes
the orientation of each component. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {p p' : V → Full s} {r r' : V → (privateTable c).R}
    {w w' : Arrangement c} {m m' : V → Option (Display B)}

namespace Opening
variable (h : Opening c x w G z p r m)
include h

theorem anchor_eq {v u} (e : p u = p v) :
    (pull c (r u)).anchor = (pull c (r v)).anchor := by
  have g := (h.parts.part (p v) ⟨⟨v,rfl⟩⟩).1
  exact (input_facts c _ _ g).anchor ⟨u,e⟩ ⟨v,rfl⟩

theorem starts (v : V) :
    Minimum G p h.assembled.data v (pull c (r v)).anchor := by
  constructor
  · obtain ⟨⟨u,hu⟩,root,_⟩ := (input_facts c _ _
      (h.parts.part (p v) ⟨⟨v,rfl⟩⟩).1).root
    have hr : (pull c (r u)).name = (pull c (r u)).anchor.1 := by
      change (pull c (r u)).root = some 0 at root
      by_contra hn
      simp [Alphabet.root,hn] at root
    have hc := (h.assembled.loc u).2.2.1 hr
    refine ⟨(u,(pull c (r u)).dir),hu,Ne.symm ((h.assembled.cross_iff h.restored _ _).mp hc),?_⟩
    rw [←h.anchor_eq hu]
    exact Prod.ext hr rfl
  · rintro ⟨u,i⟩ hu hc
    change p u = p v at hu
    have cut := (h.assembled.cross_iff h.restored u i).mpr (Ne.symm hc)
    obtain ⟨b,hb⟩ := cut
    have near := (h.assembled.loc u).2.2.2 i
    have first : (pull c (r u)).First i := by
      have left := near.2.2
      change (pull c (r u)).note.2 i = .inr b at hb
      simp only [show ((G.cut p).env (pull c ∘ r) u).self = pull c (r u) from rfl,hb] at left
      exact left.2
    rw [←h.anchor_eq hu,Prod.Lex.toLex_le_toLex]
    exact first

theorem selected : Selected c G z h.assembled.data p (pull c ∘ r) := by
  refine ⟨h.pattern,h.at_tile,fun _ => rfl,?_,h.starts⟩
  intro v
  have eq := h.assembled.file v
  rw [←h.at_site]
  exact eq

theorem rigid (q : Source t G z) (h' : Opening c x w' G z p' r' m') : w = w' := by
  obtain ⟨a,b⟩ := h.pattern.unique h'.pattern q
  subst p'
  have e : pull c ∘ r = pull c ∘ r' :=
    h.selected.unique (a.symm ▸ h'.selected)
  obtain rfl : r = r' := (groups_lift c p (G.cut p) (pull c ∘ r) h.parts.same
    (fun κ ne => (h.parts.part κ ne).1)).unique
      ⟨fun _ => rfl,h.parts⟩ ⟨fun v => (congrFun e v).symm,h'.parts⟩
  exact h.arrangement_unique h'

end Opening

theorem Source.rigid (q : Source t G z) (h : Covers c x t w) (h' : Covers c x t w') :
    w = w' := by
  obtain ⟨p,r,m,op⟩ := open_cover c q h
  obtain ⟨p',r',m',op'⟩ := open_cover c q h'
  exact op.rigid q op'

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
