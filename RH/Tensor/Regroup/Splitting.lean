module
public import RH.Tensor.Regroup.Merging
public import RH.Tensor.Regroup.Assembly
public import RH.Tensor.Regroup.Root
public import RH.Tensor.Regroup.Collect

/-! The second coordinate of the public key is read from the letter.
It is empty for every ordinary row, including the undisplayed ones.
Each occupied key therefore selects a fixed submultiset of private rows. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Slice
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s}

abbrev Slot (s : Scale) := Option (Fin (localSize s))

def suffix (a : Letter B) : Slot s :=
  if Sum.elim (fun _ => false) (fun _ => true) a = true ∧ a.row.root = none then
    some a.row.name else none

@[simp] theorem ordinary (a : Alphabet B) : suffix (.inl a : Letter B) = none := by
  simp [suffix]

def slot (a : Label B) : Slot s := a.bind suffix

abbrev pos {m : Multiset (Display B)} {κ : Full s} (i : Under m κ) : Slot s := i.val.val.2

theorem pos_inj {m : Multiset (Display B)} {κ : Full s} :
    Function.Injective (pos (m := m) (κ := κ)) :=
  fun i j h => Subtype.ext (Subtype.ext (Prod.ext (i.property.trans j.property.symm) h))

theorem show_slot {m : Multiset (Display B)} {k : Key s} {z : Label B}
    (hz : z ∈ showAt m k) : slot z = k.2 := by
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  exact congrArg Prod.snd ((Jobs.mem_fiber _).mp hu).2

theorem show_ne {m : Multiset (Display B)} (i : Index m) : showAt m i.val ≠ 0 := by
  obtain ⟨u,hu,eq⟩ := Multiset.mem_map.mp i.property
  have mem : some u.letter ∈ showAt m i.val :=
    Multiset.mem_map.mpr ⟨u,(Jobs.mem_fiber _).mpr ⟨hu,eq⟩,rfl⟩
  intro h
  rw [h] at mem
  simp only [Multiset.notMem_zero] at mem

theorem show_fiber {m : Multiset (Display B)} {κ : Full s} (i : Under m κ) :
    Jobs.fiber slot ((Jobs.fiber Display.part m κ).map (fun u => some u.letter)) (pos i) =
      showAt m i.val.val := by
  rw [← under_sum]
  exact Jobs.fiber_sum_hit slot (underShow m κ) pos (fun _ _ h => show_slot h) pos_inj i

variable (c : Code B)
local notation "U" => privateTable c

def key (q : (U).R) := suffix (read c q)

theorem tag_fiber (l : Multiset (U).R) (p : Slot s) :
    (Jobs.fiber (key c) l p).bind (tag c) = Jobs.fiber slot (l.bind (tag c)) p := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    have pure : ∀ z ∈ tag c a, slot z = key c a := by
      intro z hz
      rw [((mem_tag_iff c).mp hz).1]
      rfl
    rw [Multiset.cons_bind,map_add,Pi.add_apply,Jobs.fiber_pure _ pure,← ih]
    by_cases e : key c a = p <;> simp [Jobs.fiber,e]

theorem key_of_hit {m : Multiset (Display B)} {k : Key s}
    (z : (U).Cfg (fun _ => false)) (hit : z.rows.bind (tag c) = showAt m k)
    (q) (hq : q ∈ z.rows) : key c q = k.2 := by
  have direct {r} (hr : r ∈ z.rows) {y} (he : read c r = .inr y) : key c r = k.2 := by
    have mem : some (read c r) ∈ z.rows.bind (tag c) :=
      Multiset.mem_bind.mpr ⟨r,hr,(mem_tag_iff c).mpr ⟨rfl,.inr ⟨y,he⟩⟩⟩
    exact show_slot (hit ▸ mem)
  by_cases hl : ∀ r ∈ z.rows, ∃ a, read c r = .inl a
  · obtain ⟨r,_,_,_,d⟩ := (valid_left c z.valid hl).display
    have eq := show_slot (hit ▸ d)
    obtain ⟨a,he⟩ := hl _ hq
    change suffix (.inl (pull c r) : Letter B) = _ at eq
    simpa only [key,he,ordinary] using eq
  · push Not at hl
    obtain ⟨r,hr,hn⟩ := hl
    cases he : read c r with
    | inl a => exact (hn a he).elim
    | inr y =>
      rw [valid_right c z.valid hr he] at hq
      rw [Multiset.mem_singleton.mp hq]
      exact direct hr he

theorem fixed {m : Multiset (Display B)} {κ : Full s}
    (z : Under m κ → (U).Cfg (fun _ => false))
    (hit : ∀ i, (z i).rows.bind (tag c) = showAt m i.val.val)
    (i : Under m κ) :
    Jobs.fiber (key c) (∑ j, (z j).rows) (pos i) = (z i).rows :=
  Jobs.fiber_sum_hit (key c) (fun j => (z j).rows) pos
    (fun j => key_of_hit c (z j) (hit j)) pos_inj i

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Slice
end
end

/-! Before splitting rows by their key, only their two possible shapes
are used. The balance and the original root bound of exceptional groups
have no role in this direction. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Slice
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {m : Multiset (Display B)} {κ : Full s} {x : s.Input} (c : Code B)
local notation "U" => privateTable c

def Shape (l : Multiset (U).R) : Prop :=
  ((∀ q ∈ l, ∃ a, read c q = .inl a) ∧ (U).Valid (fun _ => false) l) ∨
    (∀ q ∈ l, (∃ y, read c q = .inr y) ∧ (U).Valid (fun _ => false) {q})

theorem shape (r : V → (U).R) (h : GroupChecked c r) : Shape c (Multiset.tab r) := by
  rcases h with ⟨he,hv⟩|⟨y,he,hv,_⟩
  · refine Or.inl ⟨?_,hv⟩
    intro q hq
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hq
    exact ⟨_,he v⟩
  · refine Or.inr ?_
    intro q hq
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hq
    exact ⟨⟨_,he v⟩,hv v⟩

private theorem right_card (l : Multiset (U).R)
    (all : ∀ q ∈ l, ∃ y, read c q = .inr y) : (l.bind (tag c)).card = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    obtain ⟨y,he⟩ := all a (Multiset.mem_cons_self ..)
    rw [Multiset.cons_bind,Multiset.card_add,ih (fun q hq => all q (Multiset.mem_cons_of_mem hq))]
    simp [tag,he,Letter.display,Nat.add_comm]

variable {l : Multiset (privateTable c).R}
    (hit : l.bind (tag c) = (Jobs.fiber Display.part m κ).map (fun u => some u.letter))

include hit in
theorem hit_key (i : Under m κ) :
    (Jobs.fiber (key c) l (pos i)).bind (tag c) = showAt m i.val.val := by
  rw [tag_fiber,hit,show_fiber]

include hit in
theorem valid (pub : Public x m) (h : Shape c l) (i : Under m κ) :
    (U).Valid (fun _ => false) (Jobs.fiber (key c) l (pos i)) := by
  have hi := hit_key c hit i
  rcases h with ⟨left,hv⟩ | right
  · have pure (q) (hq : q ∈ l) : key c q = none := by
      obtain ⟨a,ha⟩ := left q hq
      rw [key,ha,ordinary]
    rw [Jobs.fiber_pure _ pure] at hi ⊢
    by_cases e : none = pos i
    · rwa [ite_eq_left e]
    · rw [ite_eq_right e,Multiset.zero_bind] at hi
      exact (show_ne i.val hi.symm).elim
  · let w := Jobs.fiber (key c) l (pos i)
    have all (q) (hq : q ∈ w) := right q (((Jobs.mem_fiber _).mp hq).1)
    have roots (u : Display B) (hu : u ∈ Jobs.fiber Display.key m i.val.val) : u.root = true := by
      have mem : some u.letter ∈ showAt m i.val.val := Multiset.mem_map.mpr ⟨u,hu,rfl⟩
      rw [← hi] at mem
      obtain ⟨q,hq,ht⟩ := Multiset.mem_bind.mp mem
      obtain ⟨y,hy⟩ := (all q hq).1
      have eq : u.letter = .inr y := (Option.some.inj ((mem_tag_iff c).mp ht).1).trans hy
      simp [Display.root,Display.bad,eq]
    have size := pub.roots i.val.val i.val.property
    rw [Multiset.filter_eq_self.mpr roots] at size
    have card : w.card = 1 := by
      rw [← right_card c w (fun q hq => (all q hq).1)]
      change (Jobs.fiber (key c) l (pos i) |>.bind (tag c)).card = _
      rw [hi,showAt,Multiset.card_map,size]
    obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp card
    have good := (all q (by rw [hq]; exact Multiset.mem_singleton_self _)).2
    change (U).Valid _ w
    rwa [hq]

include hit in
theorem supported (h : Shape c l) (q) (hq : q ∈ l) : ∃ i : Under m κ, key c q = pos i := by
  have seen : ∃ z ∈ l.bind (tag c), slot z = key c q := by
    rcases h with ⟨left,hv⟩|right
    · obtain ⟨a,ha⟩ := left q hq
      obtain ⟨r,_,_,_,mem⟩ := (valid_left c hv left).display
      refine ⟨_,mem,?_⟩
      change suffix (.inl (pull c r) : Letter B) = key c q
      rw [key,ha,ordinary,ordinary]
    · obtain ⟨y,hy⟩ := (right q hq).1
      exact ⟨some (read c q),Multiset.mem_bind.mpr
        ⟨q,hq,(mem_tag_iff c).mpr ⟨rfl,.inr ⟨y,hy⟩⟩⟩,rfl⟩
  obtain ⟨z,hz,hkey⟩ := seen
  rw [hit,← under_sum] at hz
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hz
  exact ⟨i,hkey.symm.trans (show_slot hi)⟩

include hit in
theorem exact_sum (h : Shape c l) :
    (∑ i : Under m κ, Jobs.fiber (key c) l (pos i)) = l := by
  let f (i : Under m κ) := Jobs.fiber (key c) l (pos i)
  have pure (i) (q) (hq : q ∈ f i) := ((Jobs.mem_fiber _).mp hq).2
  apply Jobs.fiber_injective (key c)
  funext p
  by_cases mem : ∃ i : Under m κ, pos i = p
  · obtain ⟨i,rfl⟩ := mem
    exact Jobs.fiber_sum_hit (key c) f pos pure pos_inj i
  · rw [Jobs.fiber_sum_miss (key c) f pos pure p (fun i e => mem ⟨i,e⟩)]
    symm
    refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
    obtain ⟨hq,eq⟩ := (Jobs.mem_fiber _).mp hq
    obtain ⟨i,he⟩ := supported c hit h q hq
    exact mem ⟨i,he.symm.trans eq⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Slice
end
end

/-! The rows over each full public key determine the configurations at
all its occupied subkeys. This remains true when the public multiset has
repeated letters or no rows at a particular full key. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {m : Multiset (Display B)}
  {x : s.Input} (c : Code B)
local notation "U" => privateTable c

abbrev underRows (z : Bundles c m) (κ : Full s) :=
  ∑ i : Under m κ, (z i.val).rows

theorem under_fixed (z : Bundles c m) (hit : Agrees c m z) (i : Index m) :
    Jobs.fiber (Slice.key c) (underRows c z i.val.1) i.val.2 = (z i).rows :=
  Slice.fixed c (fun j : Under m i.val.1 => z j.val) (fun j => hit j.val) ⟨i,rfl⟩

theorem bundles_unique {z z' : Bundles c m} (hit : Agrees c m z) (hit' : Agrees c m z')
    (same : ∀ κ, underRows c z κ = underRows c z' κ) : z = z' := by
  funext i
  apply Knit.Cfg.ext
  rw [← under_fixed c z hit i, ← under_fixed c z' hit' i, same]

theorem bundles (pub : Public x m) (l : Full s → Multiset (U).R)
    (shape : ∀ κ, Slice.Shape c (l κ))
    (hit : ∀ κ, (l κ).bind (tag c) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter)) :
    ∃! z : Bundles c m, Agrees c m z ∧ ∀ κ, underRows c z κ = l κ := by
  let z : Bundles c m := fun i => ⟨_,Slice.valid c (hit i.val.1) pub
    (shape i.val.1) (⟨i,rfl⟩ : Under m i.val.1)⟩
  have ok : Agrees c m z := fun i => Slice.hit_key c (hit i.val.1) ⟨i,rfl⟩
  have same (κ : Full s) : underRows c z κ = l κ := by
    refine Eq.trans ?_ (Slice.exact_sum c (hit κ) (shape κ))
    apply Finset.sum_congr rfl
    intro i _
    change Jobs.fiber (Slice.key c) (l i.val.val.1) (Slice.pos i) = _
    rw [i.property]
  exact ⟨z,⟨ok,same⟩,fun _ hz => bundles_unique c hz.1 ok
    (fun κ => (hz.2 κ).trans (same κ).symm)⟩

theorem bundles_of_checked (pub : Public x m)
    {V : Full s → Type} [∀ κ, Finite (V κ)] (r : ∀ κ, V κ → (U).R)
    (checked : ∀ κ, GroupChecked c (r κ))
    (hit : ∀ κ, (Multiset.tab (r κ)).bind (tag c) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter)) :
    ∃! z : Bundles c m, Agrees c m z ∧ ∀ κ, underRows c z κ = Multiset.tab (r κ) :=
  bundles c pub _ (fun κ => Slice.shape c _ (checked κ)) hit

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The public displays and the per-part certified multisets determine
the full arrangement. Their image in the original row type has precisely
one entry for every original vertex. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] (c : Code B)
local notation "U" => privateTable c

theorem annotated_eq_tab (z : Arrangement c) (p : V → Full s) (r : V → (U).R)
    (hi : ∀ κ, byPart p r κ = inventory c z κ) :
    annotated c z = Multiset.tab (fun v => (p v,r v)) := by
  rw [annotated,← Multiset.tab_reindex (Equiv.sigmaFiberEquiv p),
    Multiset.tab_sigma,Multiset.sum_tab]
  apply Finset.sum_congr rfl
  intro κ _
  rw [← hi,byPart,Multiset.map_tab]
  apply congrArg Multiset.tab
  exact funext fun v => Prod.ext v.property.symm rfl

theorem assembledRows_eq_tab (x : s.Input) (z : Arrangement c) (p : V → Full s)
    (r : V → (U).R) (hi : ∀ κ, byPart p r κ = inventory c z κ) :
    assembledRows c x z = Multiset.tab (fun v => stamp x z.1.val (p v) (pull c (r v))) := by
  rw [← annotated_map,annotated_eq_tab c z p r hi,Multiset.map_tab]
  rfl

theorem arrangement_unique (z z' : Arrangement c) (hm : z.1.val = z'.1.val)
    (hit : Agrees c z.1.val z.2) (hit' : Agrees c z'.1.val z'.2)
    (hi : ∀ κ, inventory c z κ = inventory c z' κ) : z = z' := by
  obtain ⟨a,b⟩ := z
  obtain ⟨a',b'⟩ := z'
  obtain rfl : a = a' := Subtype.ext hm
  exact congrArg (Sigma.mk a) (bundles_unique c hit hit' hi)

theorem arrange {x : s.Input} {m : Multiset (Display B)} (pub : Public x m)
    (p : V → Full s) (r : V → (U).R)
    (checked : ∀ κ, GroupChecked c (fun v : {v // p v = κ} => r v.val))
    (hit : ∀ κ, (byPart p r κ).bind (tag c) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter)) :
    ∃! z : Arrangement c, z.1.val = m ∧ Admissible c x z ∧
      ∀ κ, byPart p r κ = inventory c z κ := by
  obtain ⟨b,⟨hb,eq⟩,_⟩ := bundles_of_checked c pub
    (fun κ (v : {v // p v = κ}) => r v.val) checked hit
  let z : Arrangement c := ⟨⟨m,x,pub⟩,b⟩
  refine ⟨z,⟨rfl,⟨pub,hb⟩,fun κ => (eq κ).symm⟩,?_⟩
  rintro y ⟨hm,⟨_,hy⟩,hi⟩
  exact arrangement_unique c y z hm hy hb (fun κ => (hi κ).symm.trans (eq κ).symm)

theorem arrange_of_groups {x : s.Input} {m : Multiset (Display B)} (pub : Public x m)
    (p : V → Full s) (r : V → (U).R) {H : Map V} (groups : GroupMaps c p r H)
    (hit : ∀ κ, (byPart p r κ).bind (tag c) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter)) :
    ∃! z : Arrangement c, z.1.val = m ∧ Admissible c x z ∧
      ∀ κ, byPart p r κ = inventory c z κ :=
  arrange c pub p r groups.checked hit

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! A pointwise decision to print a row or stay silent gives precisely
the required multiset at each part. This direction uses no injectivity of
the displayed letters. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Displays
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {c : Code B}
    {p : V → Full s} {r : V → (privateTable c).R}
    {M : Multiset (Display B)} {m : V → Option (Display B)} (h : Displays c p r M m)

include h

theorem hit (κ : Full s) :
    (byPart p r κ).bind (tag c) =
      (Jobs.fiber Display.part M κ).map (fun u => some u.letter) := by
  have aux (l : Multiset V) :
      ((l.filter (fun v => p v = κ)).map r).bind (tag c) =
        (Jobs.fiber Display.part (l.filterMap m) κ).map (fun u => some u.letter) := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons v l ih =>
      simp only [Jobs.fiber,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at ih ⊢
      cases e : m v with
      | none =>
        by_cases hp : p v = κ <;> simp [e,h.silent v e,hp,ih]
      | some u =>
        have owner := h.owner v u e
        by_cases hp : p v = κ <;> simp [e,h.posted v u e,owner,hp,ih]
  have rows : (Multiset.tab (id : V → V)).filterMap m = M := by
    rw [← h.eq,allRows,← show (Multiset.tab (id : V → V)).map m = Multiset.tab m
      from Multiset.map_tab id m,Multiset.filterMap_map]
    rfl
  specialize aux (Multiset.tab id)
  rw [rows,Multiset.filter_tab,Multiset.map_tab] at aux
  exact aux

theorem balanced {H : Map V} (g : GroupMaps c p r H) (κ : Full s) :
    Bal Env.sock (badAt M κ) := by
  have eq : badAt M κ = ((byPart p r κ).bind (tag c)).filterMap badLetter := by
    rw [h.hit,badAt,Multiset.filterMap_map]
    rfl
  rw [eq]
  rcases g.checked κ with ⟨left,_⟩|⟨y,hy,_,hb,_⟩
  · have empty : ((byPart p r κ).bind (tag c)).filterMap badLetter = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
      obtain ⟨q,hq,ht⟩ := Multiset.mem_bind.mp (mem_badLetter.mp hy)
      obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hq
      exact Sum.inr_ne_inl ((Option.some.inj ((mem_tag_iff c).mp ht).1).trans (left v))
    rw [empty]
    rfl
  · rw [byPart,bad_from_tab c _ y hy]
    exact hb

theorem arrange {x : s.Input} (pub : Public x M) {H : Map V} (g : GroupMaps c p r H) :
    ∃! z : Arrangement c, z.1.val = M ∧ Admissible c x z ∧
      ∀ κ, byPart p r κ = inventory c z κ :=
  arrange_of_groups c pub p r g h.hit

theorem assemble_rows {x : s.Input} (pub : Public x M) {H : Map V} (g : GroupMaps c p r H) :
    ∃! z : Arrangement c, z.1.val = M ∧ Admissible c x z ∧
      (∀ κ, byPart p r κ = inventory c z κ) ∧
      assembledRows c x z = Multiset.tab (fun v => stamp x M (p v) (pull c (r v))) := by
  obtain ⟨z,⟨eq,ok,hi⟩,uniq⟩ := h.arrange pub g
  exact ⟨z,⟨eq,ok,hi,by rw [assembledRows_eq_tab c x z p r hi,eq]⟩,
    fun y hy => uniq y ⟨hy.1,hy.2.1,hy.2.2.1⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Displays
end
end

/-! The empty second coordinate is reserved for the original root.
Any other occupied key denotes one exceptional vertex and records
its original short name. These two facts suffice to count roots. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {c : Code B}
    {p : V → Full s} {r : V → (privateTable c).R} {H : Map V}
    {M : Multiset (Display B)} {m : V → Option (Display B)}

private theorem main_root (u : Display B) {κ : Full s}
    (h : u.key = (κ,none)) (mark : u.root = true) : u.row.root = some 0 := by
  cases he : u.row.root with
  | none =>
    have hb : u.bad = true := by simpa [Display.root,he] using mark
    simp [Display.key,hb,he] at h
  | some a => rw [Subsingleton.elim a 0]

private theorem other_root (u : Display B) {κ : Full s} {n : Fin (localSize s)}
    (h : u.key = (κ,some n)) : u.root = true ∧ u.row.name = n := by
  have snd := congrArg Prod.snd h
  change (if u.bad ∧ u.row.root = none then some u.row.name else none) = some n at snd
  split at snd
  · rename_i he
    exact ⟨by simp [Display.root,he.1],Option.some.inj snd⟩
  · contradiction

namespace Displays
variable (d : Displays c p r M m) (g : GroupMaps c p r H)

include d g

theorem main_witness (κ : Full s) (mem : κ ∈ M.map Display.part) :
    ∃ v u, m v = some u ∧ u.key = (κ,none) ∧ u.root = true := by
  have ne : Nonempty {v // p v = κ} := by
    obtain ⟨u,hu,hp⟩ := Multiset.mem_map.mp mem
    rw [← d.eq] at hu
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    exact ⟨⟨v,(d.owner v u hv).symm.trans hp⟩⟩
  have facts := checked_facts c _ ne (g.checked κ)
  obtain ⟨w,hw⟩ := facts.root.exists
  obtain ⟨u,hu⟩ := d.vis w.val (facts.visible w (by rw [hw]; simp))
  have ep := (d.owner _ _ hu).trans w.property
  have er : u.row.root = some 0 := (congrArg Alphabet.root (d.row _ _ hu)).trans hw
  exact ⟨w.val,u,hu,by simp [Display.key,ep,er],by simp [Display.root,er]⟩

theorem main (κ : Full s) (mem : κ ∈ M.map Display.part) :
    (κ,none) ∈ M.map Display.key := by
  obtain ⟨v,u,hu,key,_⟩ := d.main_witness g κ mem
  rw [← d.eq]
  exact Multiset.mem_map.mpr ⟨u,mem_allRows.mpr ⟨v,hu⟩,key⟩

theorem roots (names : ∀ v w, p v = p w →
      (pull c (r v)).name = (pull c (r w)).name → v = w)
    (k : Key s) (mem : k ∈ M.map Display.key) :
    ((Jobs.fiber Display.key M k).filter (fun u => u.root = true)).card = 1 := by
  let X := {v // (m v).isSome}
  let f (v : X) := (m v.val).get v.property
  have tab : M = Multiset.tab f := d.eq.symm.trans (JoinMap.some_tab m)
  have printed (v : X) : m v.val = some (f v) := (Option.some_get v.property).symm
  have owner (v : X) {i} (e : (f v).key = i) : p v.val = i.1 :=
    (d.owner _ _ (printed v)).symm.trans (congrArg Prod.fst e)
  have hit : ∃! v : X, (f v).key = k ∧ (f v).root = true := by
    rcases k with ⟨κ,_|n⟩
    · have kp : κ ∈ M.map Display.part := by
        obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp mem
        exact Multiset.mem_map.mpr ⟨u,hu,congrArg Prod.fst he⟩
      obtain ⟨w,u,hw,ek,er⟩ := d.main_witness g κ kp
      let a : X := ⟨w,by simp [hw]⟩
      have ea : f a = u := Option.some.inj ((printed a).symm.trans hw)
      have pos : p w = κ := (d.owner w u hw).symm.trans (congrArg Prod.fst ek)
      have facts := checked_facts c _ (show Nonempty {v // p v = κ} from ⟨⟨w,pos⟩⟩) (g.checked κ)
      refine ⟨a,⟨(congrArg Display.key ea).trans ek,(congrArg Display.root ea).trans er⟩,?_⟩
      rintro v ⟨hv,ev⟩
      have same : (⟨v.val,owner v hv⟩ : {v // p v = κ}) = ⟨w,pos⟩ :=
        facts.root.unique ((congrArg Alphabet.root (d.row _ _ (printed v))).symm.trans
          (main_root _ hv ev)) ((congrArg Alphabet.root (d.row _ _ hw)).symm.trans
          (main_root _ ek er))
      exact Subtype.ext (congrArg (fun z : {v // p v = κ} => z.val) same)
    · rw [tab,Multiset.map_tab] at mem
      obtain ⟨v,ev⟩ := Multiset.mem_tab.mp mem
      refine ⟨v,⟨ev,(other_root _ ev).1⟩,?_⟩
      rintro w ⟨ew,_⟩
      apply Subtype.ext
      apply names _ _ ((owner w ew).trans (owner v ev).symm)
      rw [← d.row _ _ (printed w),← d.row _ _ (printed v)]
      exact (other_root _ ew).2.trans (other_root _ ev).2.symm
  obtain ⟨v,⟨hv,hr⟩,uniq⟩ := hit
  rw [tab]
  simp only [Jobs.fiber,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Multiset.filter_tab,
    Multiset.card_tab,Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subtype.ext
    ((uniq _ ⟨a.val.prop,a.prop⟩).trans (uniq _ ⟨b.val.prop,b.prop⟩).symm))⟩,
      ⟨⟨⟨v,hv⟩,hr⟩⟩⟩

end Displays
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
