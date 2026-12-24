-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Regroup.Assembly
public import RH.Tensor.Regroup.Expansion
public import RH.Tensor.Regroup.Collect

/-! Header projections commute with deleting the undisplayed vertices.
Only a marked vertex has to preserve the whole header. At an unmarked
terminal the site and the tile determine its bit request. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {x : s.Input}

private theorem rows_filter {α : Type} (z : V → B.Record) (m : V → Option (Display B))
    (f : Display B → Option α) (g : B.Record → Option α)
    (hh : ∀ v, (m v).bind f = g (z v)) :
    (allRows m).filterMap f = (Multiset.tab z).filterMap g := by
  have aux (k : Multiset V) :
      ((k.map m).filterMap id).filterMap f = (k.map z).filterMap g := by
    induction k using Multiset.induction_on with
    | empty => simp
    | cons v k ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.filterMap_cons,
        Multiset.filterMap_cons, ← hh v]
      cases m v with
      | none => simp [ih]
      | some u => simp [Multiset.filterMap_cons, ih]
  simpa only [allRows, Multiset.map_tab, id_eq] using! aux (Multiset.tab id)

theorem report_projections (z : V → B.Record) (m : V → Option (Display B))
    (vis : ∀ v, (B.marked (z v).2 ∨ ∃ j, B.kit.terminal (z v).2 = some (RingHost.early s j)) →
      ∃ u, m v = some u)
    (fields : ∀ v u, m v = some u → u.site = (z v).1.1 ∧ u.row.tile = (z v).2 ∧
      (B.marked (z v).2 → u.record = z v)) :
    (allRows m).filterMap Display.head = (Multiset.tab z).filterMap (PublicHead.head B) ∧
    (allRows m).filterMap Display.need = (Multiset.tab z).filterMap (PublicHead.need B) := by
  constructor
  · apply rows_filter
    intro v
    cases hm : m v with
    | none =>
      have ne : B.marked (z v).2 ≠ true := fun h => by
        obtain ⟨u,hu⟩ := vis v (.inl h)
        simp [hm] at hu
      simp [PublicHead.head,ne]
    | some u =>
      obtain ⟨_,ht,he⟩ := fields v u hm
      by_cases mark : B.marked (z v).2
      · exact congrArg (PublicHead.head B) (he mark)
      · simp [Display.head,PublicHead.head,Display.record,ht,mark]
  · apply rows_filter
    intro v
    cases hm : m v with
    | none =>
      have no : PublicHead.slot (B.kit.terminal (z v).2) = none := by
        cases e : PublicHead.slot (B.kit.terminal (z v).2) with
        | none => rfl
        | some j =>
          obtain ⟨u,hu⟩ := vis v (.inr ⟨j,PublicHead.slot_iff.mp e⟩)
          simp [hm] at hu
      simp [PublicHead.need,no]
    | some u =>
      obtain ⟨hp,ht,_⟩ := fields v u hm
      simp [Display.need,PublicHead.need,Display.record,hp,ht]

theorem checked_of_records (t : B.Deal x) (z : V → B.Record) (m : V → Option (Display B))
    (old : Multiset.tab z = B.records t)
    (vis : ∀ v, (B.marked (z v).2 ∨ ∃ j, B.kit.terminal (z v).2 = some (RingHost.early s j)) →
      ∃ u, m v = some u)
    (fields : ∀ v u, m v = some u → u.site = (z v).1.1 ∧ u.row.tile = (z v).2 ∧
      (B.marked (z v).2 → u.record = z v)) :
    PublicHead.Checked x ((allRows m).filterMap Display.head)
      ((allRows m).filterMap Display.need) ∧ readPin (allRows m) = t.1.1 := by
  obtain ⟨ha,hb⟩ := report_projections z m vis fields
  have ok : PublicHead.Checked x ((allRows m).filterMap Display.head)
      ((allRows m).filterMap Display.need) := by
    rw [ha,hb,old]
    exact PublicHead.checked_deal B t
  refine ⟨ok,?_⟩
  have he := ok.uniform
  rw [readPin,dite_eq_left he]
  exact (he.choose_spec (RingHost.header x t.1.1 (RingHost.origin s)) (by
    rw [ha,old,PublicHead.heads_of_deal]
    exact Multiset.mem_tab.mpr ⟨RingHost.origin s,rfl⟩)).symm

namespace Assembled
variable {c : Code B} {H : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)} (h : Assembled c x H f p m)

include h

theorem stamp_eq {v : V} {u : Display B} (hu : m v = some u) (hm : B.marked (f v).tile) :
    stamp x (allRows m) (p v) (f v) = u.record := by
  have mark : B.marked u.record.2 := by
    change B.marked u.row.tile = true
    rw [h.row v u hu]
    exact hm
  have mem : u.record.1 ∈ (allRows m).filterMap Display.head :=
    (Multiset.mem_filterMap _ _).mpr ⟨u,mem_allRows.mpr ⟨v,hu⟩,ite_eq_left mark⟩
  rw [h.pub.heads.eq] at mem
  obtain ⟨j,hj⟩ := Multiset.mem_tab.mp mem
  have e : j = u.site := congrArg Prod.fst hj
  subst j
  unfold stamp
  rw [h.at_site hu, h.pub.pin, ← h.row v u hu]
  exact Prod.ext hj rfl

theorem checked : PublicHead.Checked x
    ((Multiset.tab (fun v => stamp x (allRows m) (p v) (f v))).filterMap (PublicHead.head B))
    ((Multiset.tab (fun v => stamp x (allRows m) (p v) (f v))).filterMap (PublicHead.need B)) := by
  have q := report_projections (B:=B) (fun v => stamp x (allRows m) (p v) (f v)) m
    (fun v hv => h.vis v (hv.imp_right Or.inl)) (fun v u hu =>
      ⟨(h.at_site hu).symm,congrArg Alphabet.tile (h.row v u hu),fun hm => h.stamp_eq hu hm |>.symm⟩)
  rw [← q.1, ← q.2]
  exact h.pub.heads

theorem preamble (v : V) : B.Preamble (stamp x (allRows m) (p v) (f v)) := by
  intro j hj
  obtain ⟨u,hu⟩ := h.vis v (.inr (.inl ⟨j,hj⟩))
  have bit := h.pub.heads.head_bit (p:=u.site) (a:=j) (b:=B.kit.bit u.row.tile)
    ((Multiset.mem_filterMap _ _).mpr ⟨u,mem_allRows.mpr ⟨v,hu⟩,
      (PublicHead.need_iff B).mpr ⟨by
        change B.kit.terminal u.row.tile = _
        rw [h.row v u hu]
        exact hj,rfl,rfl⟩⟩)
  unfold stamp
  rw [h.at_site hu,h.pub.pin,← h.row v u hu]
  exact bit

theorem inputs :
    B.Inputs x (Multiset.tab fun v => stamp x (allRows m) (p v) (f v)) := by
  have eq (l : Multiset B.Record) :
      (l.filterMap (PublicHead.head B)).map PublicHead.label =
      (l.filter fun r => B.marked r.2).map (fun r => (r.1.1,r.1.2.1)) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih =>
      cases e : B.marked a.2 <;> simp [PublicHead.head,e] at ih ⊢
      · exact ih
      · exact congrArg (Multiset.cons (PublicHead.label a.1)) ih
  exact (eq _).symm.trans h.checked.inputs

end Assembled
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! A private cable test and the old wiring condition are equivalent on
the same two records. Both ends use the dictionary of the common part. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
local instance localJoinLinks11 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s}

theorem short_link {a b : Alphabet B} {u v : RingHost.Site s} (i j : Port) (S : Finset (RingHost.Site s))
    (size : S.card ≤ cap s) (hu : u ∈ S) (hv : v ∈ S)
    (nearu : ∀ l, RingHost.near s u l ∈ S)
    (au : a.rank = PublicLabels.number (cap s) S u)
    (bv : b.rank = PublicLabels.number (cap s) S v)
    (afu : a.file = fun l => PublicLabels.number (cap s) S (RingHost.near s u l))
    (bfv : b.file = fun l => PublicLabels.number (cap s) S (RingHost.near s v l)) :
    a.Linked i b j ↔ Physical (B:=B) u (a.tile,i) v (b.tile,j) := by
  have inj := (PublicLabels.number_mono size).injOn
  unfold Alphabet.Linked Physical
  apply or_congr (and_congr_right fun _ => ?_) (exists_congr fun l => and_congr_right fun _ => ?_)
  · rw [bv,au]
    refine ⟨fun h => inj hv hu h.1,?_⟩
    rintro rfl
    exact ⟨rfl,bfv.trans afu.symm⟩
  · rw [au,bv,afu,bfv]
    exact PublicLabels.checks_iff (RingHost.near s) RingHost.rev (RingHost.near_rev s) size hv (nearu l)

theorem linked_iff (x : s.Input) (pin : s.Pin) (u v : RingHost.Site s)
    (a b : B.kit.R) (i j : Port) :
    B.Linked (((u,RingHost.input x u,pin),a),i) (((v,RingHost.input x v,pin),b),j) ↔
      Physical (B:=B) u (a,i) v (b,j) := by
  unfold RingHost.Bus.Linked Physical
  apply or_congr (and_congr_right fun _ => ?_) (exists_congr fun l => and_congr_right fun _ => ?_)
  · exact ⟨fun h => congrArg Prod.fst h,fun h => by subst v; rfl⟩
  · exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

namespace Assembled
variable {V : Type} [Finite V] {c : Code B} {x : s.Input} {H G : Map V}
    {f : V → Alphabet B} {p : V → Full s} {m : V → Option (Display B)}
    (h : Assembled c x H f p m) (g : Restored H G f m)

include h g
theorem physical (d : Dart V) :
    Physical (B:=B) (station (allRows m) (p d.1) (f d.1)) ((f d.1).tile,d.2)
      (station (allRows m) (p (G.flip d).1) (f (G.flip d).1))
      ((f (G.flip d).1).tile,(G.flip d).2) := by
  by_cases hc : (f d.1).crosses d.2
  · exact h.cross_physical g d hc
  have eq := (h.uncut_near g d hc).2
  have hs : sites (allRows m) (p (G.flip d).1) = sites (allRows m) (p d.1) :=
    congrArg _ eq
  exact (short_link _ _ _ (h.short d.1) (h.inside _) (by rw [←hs]; exact h.inside _)
    (h.neighbor _) (h.rank _)
    (by rw [←hs]; exact h.rank _) (h.file _) (by rw [←hs]; exact h.file _)).mp
    (h.uncut_link g d hc)

theorem linked (d : Dart V) :
    let z := fun v => stamp x (allRows m) (p v) (f v)
    B.Linked (onDart z d) (onDart z (G.flip d)) :=
  (linked_iff (B:=B) x (readPin (allRows m)) _ _ _ _ _ _).mpr (h.physical g d)

end Assembled
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! A restored map satisfies both original tests. In particular it
determines an actual deal, so the original input theorem supplies
injectivity before the cut is checked. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled

variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {c : Code B}
    {x : s.Input} {H G : Map V} {f : V → Alphabet B} {p : V → Full s}
    {m : V → Option (Display B)} (h : Assembled c x H f p m) (g : Restored H G f m)
include h g

theorem woven :
    B.Woven G (fun v => stamp x (allRows m) (p v) (f v)) :=
  fun v => ⟨h.preamble v,fun i => h.linked g (v,i)⟩

theorem stamped_injective :
    Function.Injective (fun v => stamp x (allRows m) (p v) (f v)) :=
  JoinMap.injective_of_inputs B G _ (h.woven g) h.inputs

theorem cut_stamp : G.cut p = H :=
  h.cut_of_injective g (stamp x (allRows m)) (h.stamped_injective g)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
end
end

/-! The original input theorem already gives distinct stamped records.
A complete vertex name stores exactly the station and the encoded tile,
so the recovered short certificate needs no extra injectivity test. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
open Separator Function
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {c : Code B} {x : s.Input} {H G : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}
    (h : Assembled c x H f p m) (res : Restored H G f m)

include h res

theorem origin_injective : Injective (originOf c f p m) := by
  intro v w eq
  have names : (pointOf f p m v,c (f v).tile) = (pointOf f p m w,c (f w).tile) :=
    packed_injective eq
  obtain ⟨site,tile⟩ := Prod.mk.inj names
  apply h.stamped_injective res
  exact Prod.ext (congrArg (fun i => (i,RingHost.input x i,readPin (allRows m))) site) (c.injective tile)

variable [Fintype V]

theorem restored_record : h.data.Checked G (originOf c f p m) (pointOf f p m) := by
  exact h.rank_checked res (h.origin_injective res)

theorem restored_unique {a : RankSep.Record s V}
    (ha : a.Checked G (originOf c f p m) (pointOf f p m)) : h.data = a := by
  exact (h.restored_record res).unique ha (h.origin_injective res)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
end
end
