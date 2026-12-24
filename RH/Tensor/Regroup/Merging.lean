module
public import RH.Tensor.Regroup.Tiles
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Regroup.Assembly

/-! Work over the small keys above a single part. The public checks need
only reserve one of these keys for displays that show an original root.
Exceptional panels show a single letter. This already bounds the number
of original roots among all their displays. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {I : Type}

def showsRoot (d : Multiset (Label B)) : Prop :=
  ∃ a : Letter B, some a ∈ d ∧ a.row.root = some 0

def oneCenter (d : I → Multiset (Label B)) : Prop :=
  ∀ i j, showsRoot (d i) → showsRoot (d j) → i = j

theorem oneCenter_of_slot {D : Type} (d : I → Multiset (Label B)) (slot : I → Option D)
    (inj : Function.Injective slot)
    (reserved : ∀ i a, some a ∈ d i → a.row.root = some 0 → slot i = none) :
    oneCenter d := by
  rintro i j ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
  exact inj ((reserved i a ha ea).trans (reserved j b hb eb).symm)

namespace Merge
variable [Fintype I] (c : Code B) (z : I → (privateTable c).Cfg (fun _ => false))
  (d : I → Multiset (Label B)) (hit : ∀ i, (z i).rows.bind (tag c) = d i)

def bads := (∑ i, d i).filterMap badLetter

theorem mem_bads {y : BadLetter B} :
    y ∈ bads d ↔ ∃ i, some (.inr y) ∈ d i := by
  rw [bads,mem_badLetter]
  simp [Multiset.mem_sum]

include hit in
theorem accepted (y : BadLetter B) (hy : y ∈ bads d) : badAccept c y := by
  obtain ⟨i,hi⟩ := (mem_bads d).mp hy
  rw [← hit i] at hi
  exact (right_tag c (z i).valid hi).2.2

private def num : Multiset (Label B) →+ ℕ where
  toFun m := ((m.filterMap badLetter).map badRoot).count (some 0)
  map_zero' := by simp
  map_add' := by intros; simp

private theorem num_pos {m : Multiset (Label B)} (h : num m ≠ 0) :
    ∃ y : BadLetter B, some (.inr y) ∈ m ∧ badRoot y = some 0 := by
  obtain ⟨y,hy,eq⟩ := Multiset.mem_map.mp
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero
      (show ((m.filterMap badLetter).map badRoot).count (some 0) ≠ 0 from h)))
  exact ⟨y,mem_badLetter.mp hy,eq⟩

include hit in
theorem root_le (one : oneCenter d) : ((bads d).map badRoot).count (some 0) ≤ 1 := by
  change num (∑ i, d i) ≤ 1
  rw [map_sum]
  by_cases h : ∃ i, num (d i) ≠ 0
  · obtain ⟨i,hi⟩ := h
    obtain ⟨y,hy,ey⟩ := num_pos hi
    have ri : showsRoot (d i) := ⟨.inr y,hy,ey⟩
    have small (j : I) (_ : j ∈ Finset.univ) (ne : j ≠ i) : num (d j) = 0 := by
      by_contra hn
      obtain ⟨v,hv,ev⟩ := num_pos hn
      exact ne (one j i ⟨.inr v,hv,ev⟩ ri)
    rw [Finset.sum_eq_single i small (by simp)]
    rw [← hit i] at hy ⊢
    rw [(right_tag c (z i).valid hy).2.1]
    change ({badRoot y} : Multiset (Option (Fin 1))).count (some 0) ≤ 1
    simp [ey]
  · push Not at h
    simp [h]

include hit in
theorem no_ordinary (one : oneCenter d) (hb : Bal Env.sock (bads d)) (hne : bads d ≠ 0)
    (i : I) (a : Alphabet B) : some (.inl a) ∉ d i := by
  intro h
  obtain ⟨y,hy,er⟩ := bad_root_exists c (bads d) (accepted c z d hit) hne hb
    (root_le c z d hit one)
  obtain ⟨j,hj⟩ := (mem_bads d).mp hy
  have root : showsRoot (d i) := by
    rw [← hit i] at h ⊢
    obtain ⟨r,_,hr,_,display⟩ := (left_tag c (z i).valid h).1.display
    exact ⟨.inl (pull c r),display,hr⟩
  obtain rfl : i = j := one i j root ⟨.inr y,hj,er⟩
  rw [← hit i] at h hj
  rw [(right_tag c (z i).valid hj).2.1] at h
  simp at h

end Merge
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Merge all private configurations over a fixed long key. A public
origin shared by the original roots rules out a mixture of normal and
exceptional records. Only the exceptional sockets need to be balanced
again at this level. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Merge
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {I V : Type} [Fintype I] [Finite V]
  (c : Code B) (z : I → (privateTable c).Cfg (fun _ => false))
  (d : I → Multiset (Label B)) (hit : ∀ i, (z i).rows.bind (tag c) = d i)

include hit in
theorem all_left (empty : bads d = 0) (i : I) (r) (hr : r ∈ (z i).rows) :
    read c r = .inl (pull c r) := by
  cases he : read c r with
  | inl a => unfold pull; rw [he]; rfl
  | inr y =>
    have hy : y ∈ bads d := (mem_bads d).mpr ⟨i,by
      rw [← hit i]
      exact Multiset.mem_bind.mpr ⟨r,hr,by simp [tag,he,Letter.display]⟩⟩
    simp [empty] at hy

include hit in
theorem one_key (one : oneCenter d) (empty : bads d = 0) : Subsingleton I := by
  have root (i : I) : showsRoot (d i) := by
    obtain ⟨q,_,hq,_,showed⟩ := (valid_left c (z i).valid
      (fun r hr => ⟨_,all_left c z d hit empty i r hr⟩)).display
    rw [← hit i]
    exact ⟨.inl (pull c q),showed,hq⟩
  exact ⟨fun i j => one i j (root i) (root j)⟩

include hit in
theorem all_right (one : oneCenter d) (hb : Bal Env.sock (bads d)) (hne : bads d ≠ 0)
    (i : I) : ∃ r y, (z i).rows = {r} ∧ read c r = .inr y := by
  obtain ⟨a,ha⟩ := has_tag c (z i).valid
  rcases a with a | y
  · exact (no_ordinary c z d hit one hb hne i a ((hit i) ▸ ha)).elim
  obtain ⟨r,er,eq⟩ := (right_tag c (z i).valid ha).1
  exact ⟨r,y,er,eq⟩

include hit in
theorem displays (r : V → (privateTable c).R)
    (eq : Multiset.tab r = ∑ i, (z i).rows) :
    (Multiset.tab r).bind (tag c) = ∑ i, d i := by
  let emit : Multiset (privateTable c).R →+ Multiset (Label B) :=
    { toFun m := m.bind (tag c),map_zero' := by simp,map_add' := by intros; simp }
  change emit (Multiset.tab r) = _
  rw [eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => hit i

include hit in
theorem checked [Nonempty I] (one : oneCenter d) (hb : Bal Env.sock (bads d))
    (r : V → (privateTable c).R) (eq : Multiset.tab r = ∑ i, (z i).rows) :
    GroupChecked c r := by
  have locate (v : V) : ∃ i, r v ∈ (z i).rows := by
    have mem : r v ∈ Multiset.tab r := Multiset.mem_tab.mpr ⟨v,rfl⟩
    rw [eq] at mem
    simpa [Multiset.mem_sum] using mem
  by_cases empty : bads d = 0
  · have sub := one_key c z d hit one empty
    obtain ⟨i⟩ := ‹Nonempty I›
    refine Or.inl ⟨?_,?_⟩
    · intro v
      obtain ⟨j,hj⟩ := locate v
      exact all_left c z d hit empty j _ hj
    · rw [eq,Finset.sum_eq_single i (fun j _ ne => (ne (sub.elim j i)).elim) (by simp)]
      exact (z i).valid
  · have each (v : V) : ∃ y, read c (r v) = .inr y ∧
        (privateTable c).Valid (fun _ => false) {r v} := by
      obtain ⟨i,hi⟩ := locate v
      obtain ⟨a,y,e,ha⟩ := all_right c z d hit one hb empty i
      rw [e] at hi
      rw [Multiset.mem_singleton.mp hi]
      exact ⟨y,ha,e ▸ (z i).valid⟩
    choose y hy using each
    have same : bads d = Multiset.tab y := by
      rw [bads,← displays c z d hit r eq]
      exact bad_from_tab c r y fun v => (hy v).1
    refine Or.inr ⟨y,fun v => (hy v).1,fun v => (hy v).2,?_,?_⟩
    · rw [← same]
      exact hb
    · rw [← same]
      exact root_le c z d hit one

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Merge
end
end

/-! Split one public part into its occupied keys. Mapping and filtering
the resulting sum preserves every occurrence. The original roots can
only be displayed at the key whose second component is empty. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} (m : Multiset (Display B)) (κ : Full s)

abbrev Under := {i : Index m // i.val.1 = κ}
def underShow (i : Under m κ) := showAt m i.val.val

theorem under_fibers :
    (∑ i : Under m κ, Jobs.fiber Display.key m i.val.val) = Jobs.fiber Display.part m κ := by
  let f (i : Under m κ) := Jobs.fiber Display.key m i.val.val
  let key (i : Under m κ) := i.val.val
  have hk (i) (u) (hu : u ∈ f i) : u.key = key i := ((Jobs.mem_fiber _).mp hu).2
  have inj : Function.Injective key := fun _ _ h => Subtype.ext (Subtype.ext h)
  apply Jobs.fiber_injective Display.key
  funext k
  by_cases h : ∃ i, key i = k
  · obtain ⟨i,rfl⟩ := h
    rw [Jobs.fiber_sum_hit Display.key f key hk inj i]
    apply Multiset.ext.mpr
    intro u
    change (Jobs.fiber Display.key m (key i)).count u = _
    by_cases he : u.key = key i
    · have hp : u.part = κ := (congrArg Prod.fst he).trans i.property
      simp [Jobs.fiber,he,hp]
    · simp [Jobs.fiber,he]
  · rw [Jobs.fiber_sum_miss Display.key f key hk k (fun i hi => h ⟨i,hi⟩)]
    symm
    refine Multiset.eq_zero_of_forall_notMem fun u hu => ?_
    obtain ⟨hu,he⟩ := (Jobs.mem_fiber _).mp hu
    obtain ⟨hu,hp⟩ := (Jobs.mem_fiber _).mp hu
    exact h ⟨⟨⟨u.key,Multiset.mem_map.mpr ⟨u,hu,rfl⟩⟩,hp⟩,he⟩

theorem under_sum :
    (∑ i, underShow m κ i) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter) := by
  rw [← under_fibers]
  exact (map_sum (Multiset.mapAddMonoidHom (fun u : Display B => some u.letter)) _ _).symm

theorem under_bads : Merge.bads (underShow m κ) = badAt m κ := by
  rw [Merge.bads,under_sum,badAt,Multiset.filterMap_map]
  rfl

theorem under_one : oneCenter (underShow m κ) := by
  apply oneCenter_of_slot _ (fun i => i.val.val.2)
  · intro i j eq
    exact Subtype.ext (Subtype.ext (Prod.ext (i.property.trans j.property.symm) eq))
  · intro i a ha hr
    obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp ha
    have he' := Option.some.inj he
    have root : u.row.root = some 0 := (congrArg (fun a : Letter B => a.row.root) he').trans hr
    have eq := ((Jobs.mem_fiber _).mp hu).2
    rw [← eq]
    simp [Display.key,root]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! For each original part, collect the private rows and the public
displays over its occupied keys. Compare the two multisets before making
any choice of a numbering. Empty parts do not assert a root. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
open scoped Classical

variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] {x : s.Input}
    (c : Code B) {m : Multiset (Display B)} (h : Public x m)
    (z : Index m → (privateTable c).Cfg (fun _ => false))
    (hit : ∀ i, (z i).rows.bind (tag c) = showAt m i.val)
    (κ : Full s) (r : V → (privateTable c).R)
    (htab : Multiset.tab r = ∑ i : Under m κ, (z i.val).rows)

include hit htab in
theorem under_displays :
    (Multiset.tab r).bind (tag c) =
      (Jobs.fiber Display.part m κ).map (fun u => some u.letter) :=
  (Merge.displays c (fun i : Under m κ => z i.val) (underShow m κ)
    (fun i => hit i.val) r htab).trans (under_sum m κ)

include h hit htab in
theorem under_checked : GroupChecked c r := by
  have hb : Bal Env.sock (Merge.bads (underShow m κ)) := by rw [under_bads]; exact h.bal κ
  by_cases ne : Nonempty (Under m κ)
  · exact Merge.checked c (fun i : Under m κ => z i.val) (underShow m κ)
      (fun i => hit i.val) (under_one m κ) hb r htab
  · have empty (v : V) : False := by
      have hv : r v ∈ Multiset.tab r := Multiset.mem_tab.mpr ⟨v,rfl⟩
      rw [htab] at hv
      obtain ⟨i,_⟩ := Multiset.mem_sum.mp hv
      exact ne ⟨i⟩
    let y : V → BadLetter B := fun v => (empty v).elim
    have hr (v) : read c (r v) = .inr (y v) := (empty v).elim
    have same : Merge.bads (underShow m κ) = Multiset.tab y := by
      rw [Merge.bads,under_sum,← under_displays c z hit κ r htab]
      exact bad_from_tab c r y hr
    refine Or.inr ⟨y,hr,fun v => (empty v).elim,?_,?_⟩
    · rw [← same]
      exact hb
    · rw [← same]
      exact Merge.root_le c (fun i : Under m κ => z i.val) (underShow m κ)
        (fun i => hit i.val) (under_one m κ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Give a private row its part name before forgetting any information.
The rows may then be aligned to any fixed enumeration of the old table. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open scoped Classical

variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] (c : Code B)

def inventory (z : Arrangement c) (κ : Full s) :=
  ∑ i : Under z.1.val κ, (z.2 i.val).rows

def annotated (z : Arrangement c) :=
  ∑ κ : Full s, (inventory c z κ).map (Prod.mk κ)

theorem inventory_map {J : Type} (z : Arrangement c) (d : Full s → (privateTable c).R → J) :
    ∑ κ, (inventory c z κ).map (d κ) =
      ∑ k, (z.2 k).rows.map (d k.val.1) := by
  rw [← Fintype.sum_fiberwise (fun k : Index z.1.val => k.val.1)
       (fun k => (z.2 k).rows.map (d k.val.1))]
  apply Finset.sum_congr rfl
  intro κ _
  refine (map_sum (Multiset.mapAddMonoidHom (d κ)) _ _).trans ?_
  exact Finset.sum_congr rfl fun i _ => by
    change (z.2 i.val).rows.map (d κ) = _
    rw [i.property]

def oldRow (x : s.Input) (z : Arrangement c) (a : Full s × (privateTable c).R) :=
  stamp x z.1.val a.1 (pull c a.2)

theorem annotated_map (x : s.Input) (z : Arrangement c) :
    (annotated c z).map (oldRow c x z) = assembledRows c x z := by
  refine (map_sum (Multiset.mapAddMonoidHom (oldRow c x z)) _ _).trans ?_
  refine Eq.trans ?_ (inventory_map c z (fun κ => stamp x z.1.val κ ∘ pull c))
  exact Finset.sum_congr rfl fun i _ => Multiset.map_map ..

theorem annotated_at (z : Arrangement c) (κ : Full s) :
    (Jobs.fiber Prod.fst (annotated c z) κ).map Prod.snd = inventory c z κ := by
  have comp (i) (u) (h : u ∈ (inventory c z i).map (Prod.mk i)) : u.1 = i := by
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp h
    rfl
  rw [annotated,Jobs.fiber_sum_hit _ _ (fun k => k) comp Function.injective_id κ,
    Multiset.map_map]
  exact Multiset.map_id' _

def byPart {J : Type} (p : V → Full s) (f : V → J) (κ : Full s) : Multiset J :=
  Multiset.tab fun v : {v // p v = κ} => f v.val

theorem fibers_tab {J : Type} (p : V → Full s) (f : V → J) (κ : Full s) :
    (Jobs.fiber Prod.fst (Multiset.tab fun v => (p v, f v)) κ).map Prod.snd =
      byPart p f κ := by
  simp only [Jobs.fiber,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Multiset.filter_tab,Multiset.map_tab]
  rfl

theorem present_rows (x : s.Input) (z : Arrangement c) (f : V → B.Record)
    (eq : assembledRows c x z = Multiset.tab f) :
    ∃ p : V → Full s, ∃ r : V → (privateTable c).R,
      (∀ v, stamp x z.1.val (p v) (pull c (r v)) = f v) ∧
      ∀ κ, byPart p r κ = inventory c z κ := by
  obtain ⟨g,h,e⟩ := Multiset.exists_tab_of_map_eq ((annotated_map c x z).trans eq)
  refine ⟨Prod.fst ∘ g, Prod.snd ∘ g, e, fun κ => ?_⟩
  rw [← fibers_tab,← annotated_at c z κ,← h]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
