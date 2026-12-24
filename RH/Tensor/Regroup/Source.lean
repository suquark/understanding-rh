-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Regroup.Merging
public import RH.Tensor.Regroup.Snapshot
public import RH.Tensor.Regroup.Collect
public import RH.Tensor.Regroup.Bounds

/-! Number the old vertices once, using the station as the high digit.
Injectivity uses only the old input assignment, which fixes the bit and
the pin at each station. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator Function
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
  {t : B.Deal x} {G : Map V} {z : V → B.Record}

def address (c : Code B) (z : V → B.Record) (v : V) :=
  packed ((z v).1.1,c (z v).2)

def places (z : V → B.Record) (v : V) := (z v).1.1

structure Source (t : B.Deal x) (G : Map V) (z : V → B.Record) : Prop where
  old : Multiset.tab z = B.records t
  woven : B.Woven G z
  unique : ∀ H, B.Woven H z → H = G
  connected : G.Preconn
  limited : G.Limited (s.N*s.L)
  small : Nat.card V ≤ s.N * s.B (peak+gap/4)
  header : ∀ v, (z v).1 = (places z v,RingHost.input x (places z v),t.1.1)
  distinct : Injective z

theorem Source.of_run
    (size : ∑ i, (t.2 i).rows.card ≤ s.N * s.B (peak+gap/4)) (r : RingHost.Bus.Run t) :
    letI := Fintype.ofFinite (Sigma r.V)
    Source t r.map r.f := by
  let := Fintype.ofFinite (Sigma r.V)
  refine ⟨r.tab_f,r.woven,r.unique,r.connected,r.limited,?_,fun _ => rfl,r.inj⟩
  rw [← Multiset.card_tab r.f, r.tab_f, RingHost.Bus.records,Multiset.card_sum]
  simpa only [Multiset.card_map] using! size

variable (c : Code B)

omit [Fintype V] in
theorem address_real (z : V → B.Record) (v : V) :
    ∃ a : Fin (pad s), address c z v = RankSep.pack s (cap s) (places z v) a :=
  ⟨_,rfl⟩

theorem Source.injective (h : Source t G z) : Injective (address c z) := by
  intro v w eq
  have hp := Prod.mk.inj (packed_injective eq)
  have hs : places z v = places z w := hp.1
  apply h.distinct
  refine Prod.ext ?_ (c.injective hp.2)
  rw [h.header,h.header,hs]

structure Pattern (G : Map V) (z : V → B.Record) (a : RankSep.Record s V)
    (p : V → Full s) : Prop where
  checked : a.Checked G (address c z) (places z)
  parts : ∀ v, RankSep.part (address c z) a.decode v = packed (p v)

theorem Source.pattern (h : Source t G z) :
    ∃ a : RankSep.Record s V, ∃ p, Pattern c G z a p := by
  obtain ⟨a,ha,_⟩ := RankSep.Record.exactly_once (address_real c z) G (h.injective c)
  choose b he using fun v => RankSep.name_real (address_real c z) (h.injective c)
    ha.valid v (Fin.last (count s))
  exact ⟨a,fun v => (RankSep.traceOf s (address c z) a.decode v (Fin.last _),b v),ha,he⟩

variable {c} {a a' : RankSep.Record s V} {p p' : V → Full s}

theorem Pattern.unique (h : Pattern c G z a p) (h' : Pattern c G z a' p')
    (q : Source t G z) : a = a' ∧ p = p' := by
  obtain rfl := h.checked.unique h'.checked (q.injective c)
  exact ⟨rfl,funext fun v => packed_injective ((h.parts v).symm.trans (h'.parts v))⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The separator names are an injective encoding of the public part
names. Thus both conventions cut exactly the same darts, and each part
has exactly the same vertex predicate in the two conventions. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
open Separator
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {a : RankSep.Record s V} {p : V → Full s}
    (hu : Pattern c G z a p) (h : Source t G z)

include hu

theorem part_eq (κ : Full s) :
    (fun v => p v = κ) = (fun v => RankSep.part (address c z) a.decode v = packed κ) := by
  funext v
  rw [hu.parts,packed_injective.eq_iff]

theorem marked_eq :
    G.crosses p = G.crosses (RankSep.part (address c z) a.decode) := by
  funext d
  rw [Map.crosses,Map.crosses,hu.parts,hu.parts,Ne,Ne,packed_injective.eq_iff]

theorem cross_eq :
    G.cross p = G.cross (RankSep.part (address c z) a.decode) :=
  congrArg (fun P : Dart V → Prop => Nat.card (Subtype P)) hu.marked_eq

include h

theorem bounds : RankSep.Bounds s G (address c z) a.decode :=
  RankSep.bounds s (h.injective c) hu.checked.valid h.connected h.limited

theorem cutPart : Cut G (fun v => ((z v).1.1,c (z v).2)) p s.mesoShrink s.mesoSize := by
  have cert := (hu.bounds h).cut
  constructor
  · intro κ
    rw [hu.part_eq κ]
    exact cert.part _
  · intro v
    obtain ⟨w,e,f⟩ := cert.leader v
    rw [hu.parts,hu.parts] at e
    rw [hu.parts] at f
    exact ⟨w,packed_injective e,packed_injective f⟩
  · intro κ
    change Nat.card (Subtype (fun v => p v = κ)) ≤ _
    rw [hu.part_eq κ]
    exact cert.small _
  · intro k sparse
    rw [hu.cross_eq]
    exact cert.bound k sparse

theorem connected (κ : Full s) :
    ((G.cut p).induce (p · = κ)).Preconn := by
  rw [G.cut_induce]
  exact (hu.cutPart h).part κ

theorem small (κ : Full s) : Nat.card {v // p v = κ} ≤ s.mesoSize :=
  (hu.cutPart h).small κ

theorem cross : G.cross p ≤ s.N * s.B (peak - 3*gap/2) := by
  rw [hu.cross_eq]
  exact (hu.bounds h).cross_le h.small

theorem has_cut (v : V) :
    ∃ d : Dart V, p d.1 = p v ∧ (z d.1).1.1 = (z v).1.1 ∧ G.crosses p d := by
  have inputs : B.Inputs x (Multiset.tab z) := by rw [h.old]; exact B.inputs t
  obtain ⟨d,e,l,u,_⟩ := JoinMap.cross_inputs B G z p h.woven (hu.small h) inputs v
  exact ⟨d,e,l,u⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Pattern
end
end

/-! The public and private fields of a canonical short certificate.
When the edge stays in one part, both ends have the same ordered set
of stations. At a cut, only the history is translated between the two
station lists. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep.Record.Checked
open Function
variable {s : Scale} {V : Type} [Fintype V] {G : Map V}
  {site : V → RingHost.Site s} {n : V → Fin (Global s)} {a : Record s V}
  (h : a.Checked G n site)

include h

theorem post_eq (v : V) :
    entry (a.names v) (a.posts v).1 = (n v,a.decode v) :=
  Prod.ext (h.vertex v) rfl

theorem post_own (v : V) :
    raise (a.names v) (price s) (history (price s) (a.posts v).1) =
      history (price s) (n v,a.decode v) := by
  rw [← history_entry,h.post_eq v]

theorem key_eq (v : V) :
    a.names v (last (a.posts v).1) = part n a.decode v :=
  congrFun (congrArg Prod.fst (h.post_own v)) _

theorem sets_eq {v w : V} (hp : part n a.decode w = part n a.decode v) :
    a.sets w = a.sets v := by
  rw [h.exact_sites w,h.exact_sites v,needed,needed,hp]

theorem names_eq {v w : V} (hp : part n a.decode w = part n a.decode v) :
    a.names w = a.names v := by
  unfold Record.names
  congr 1
  exact h.sets_eq hp

theorem same_key {v w : V} (hp : part n a.decode w = part n a.decode v) :
    last (a.posts w).1 = last (a.posts v).1 := by
  apply (a.names v).injective
  rw [h.key_eq,←h.names_eq hp,h.key_eq,hp]

theorem post_inside (v : V) (i : Port)
    (hp : part n a.decode (G.flip (v,i)).1 = part n a.decode v) :
    (a.posts v).2 i = .inl ((a.posts (G.flip (v,i)).1).1,(G.flip (v,i)).2) := by
  have eq := h.edge v i
  erw [peer,ite_eq_left hp] at eq
  let e := a.names v
  have he : Injective (onDart (entry (t:=depth s) e)) := fun _ _ u =>
    Prod.ext (entry_injective e (Prod.mk.inj u).1) (Prod.mk.inj u).2
  apply he.sumMap (raise_injective e (price s))
  change (a.full v).2 i = .inl (entry (a.names v) (a.posts (G.flip (v,i)).1).1,
    (G.flip (v,i)).2)
  rw [eq,← h.names_eq hp,h.post_eq]

theorem post_outside (v : V) (i : Port)
    (hp : part n a.decode (G.flip (v,i)).1 ≠ part n a.decode v) :
    ∃ path, (a.posts v).2 i = .inr path ∧
      raise (a.names v) (price s) path =
        history (price s) (n (G.flip (v,i)).1,a.decode (G.flip (v,i)).1) := by
  have eq := h.edge v i
  erw [peer,ite_eq_right hp] at eq
  unfold Record.full expand at eq
  cases path : (a.posts v).2 i with
  | inl y => simp only [path,Sum.map_inl,reduceCtorEq] at eq
  | inr y =>
    simp only [path,Sum.map_inr,Sum.inr.injEq] at eq
    exact ⟨_,rfl,eq⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.RankSep.Record.Checked
end
end

/-! A block uses its own ordered list of stations. The short name
of a record has the station's rank as high digit and the same tile code
as the original record as low digit. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
local instance localRankSepPath12 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Fintype V]
  {G : Map V} {z : V → B.Record} {c : Code B} {a : RankSep.Record s V} {p : V → Full s}

def pathAt (c : Code B) (z : V → B.Record) (a : RankSep.Record s V) (v : V) : Track s :=
  RankSep.traceOf s (address c z) a.decode v

def Follows (c : Code B) (z : V → B.Record) (a : RankSep.Record s V)
    (v w : V) (b : History s) : Prop :=
  RankSep.raise (a.names v) (rate s) b =
    RankSep.history (rate s) (address c z w,a.decode w)

omit [Fintype V] in
@[simp] theorem pathAt_zero (c : Code B) (z : V → B.Record) (a : RankSep.Record s V)
    (v : V) : pathAt c z a v 0 = places z v :=
  RankSep.first_site (address_real c z) v

namespace Pattern
variable (h : Pattern c G z a p)
include h

theorem same {v w : V} :
    RankSep.part (address c z) a.decode w = RankSep.part (address c z) a.decode v ↔
      p w = p v := by
  rw [h.parts w,h.parts v,packed_injective.eq_iff]

theorem sets_eq {v w : V} (e : p w = p v) : a.sets w = a.sets v :=
  h.checked.sets_eq (h.same.mpr e)

theorem same_key {v w : V} (e : p w = p v) :
    RankSep.last (a.posts w).1 = RankSep.last (a.posts v).1 :=
  h.checked.same_key (h.same.mpr e)

theorem mem (v : V) : places z v ∈ a.sets v :=
  ((RankSep.table_iff s (a.sets v) (a.fits v) (a:=c (z v).2)
    (p:=places z v) (i:=(a.posts v).1.1)).mp (h.checked.vertex v)).1

theorem neighbor (v : V) (i : RingHost.Dir) : RingHost.near s (places z v) i ∈ a.sets v := by
  rw [h.checked.exact_sites v]
  exact (RankSep.mem_regionSites ..).mpr (.inr (.inl ⟨v,rfl,i,rfl⟩))

theorem digits (v : V) :
    (a.posts v).1.1 = finProdFinEquiv
      (PublicLabels.number (cap s) (a.sets v) (places z v),c (z v).2) :=
  ((RankSep.table_iff s (a.sets v) (a.fits v)).mp (h.checked.vertex v)).2

theorem rank (v : V) : (finProdFinEquiv.symm (a.posts v).1.1).1 =
    PublicLabels.number (cap s) (a.sets v) (places z v) := by
  rw [h.digits,Equiv.symm_apply_apply]

theorem own (v : V) :
    Follows c z a v v (RankSep.history (rate s) (a.posts v).1) :=
  h.checked.post_own v

theorem inside (v : V) (i : Port) (e : p (G.flip (v,i)).1 = p v) :
    (a.posts v).2 i = .inl ((a.posts (G.flip (v,i)).1).1,(G.flip (v,i)).2) :=
  h.checked.post_inside v i (h.same.mpr e)

theorem outside (v : V) (i : Port) (e : p (G.flip (v,i)).1 ≠ p v) :
    ∃ b, (a.posts v).2 i = .inr b ∧ Follows c z a v (G.flip (v,i)).1 b :=
  h.checked.post_outside v i (h.same.not.mpr e)

end Pattern
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The same vertex history can be sent through different local orders.
Its public names and all loads agree, even though the station ranks can
differ between the two ends of a cut. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
local instance localRankSepTransfer11 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {V : Type}
  {z : V → B.Record} {c : Code B} {a : RankSep.Record s V} {v w u : V}
  {b d : History s}

namespace Follows
variable (f : Follows c z a v w b)
include f

theorem name (j : Times s) :
    a.names v (b.1 j) = RankSep.name (address c z) a.decode j w :=
  congrFun (congrArg Prod.fst f) j

theorem load (j : Fin (count s)) :
    (b.2 j).val = Round.loadOf (rate s) (a.decode w j).1 :=
  congrArg Fin.val (congrFun (congrArg Prod.snd f) j)

theorem digit (j : Times s) : (finProdFinEquiv.symm (b.1 j)).2 =
    (finProdFinEquiv.symm (RankSep.name (address c z) a.decode j w)).2 := by
  rw [← f.name j]
  exact (RankSep.low _ _ _).symm

theorem equal (g : Follows c z a u w d) :
    fullPath (pathAt c z a w) b = fullPath (pathAt c z a w) d :=
  funext fun j => Prod.ext rfl ((f.digit j).trans (g.digit j).symm)

theorem loads (g : Follows c z a u w d) : b.2 = d.2 :=
  funext fun j => Fin.ext ((f.load j).trans (g.load j).symm)

theorem pair (g : Follows c z a u w d) :
    (fullPath (pathAt c z a w) b,b.2) = (fullPath (pathAt c z a w) d,d.2) :=
  Prod.ext (f.equal g) (f.loads g)

variable [Fintype V] {G : Map V} {p : V → Full s}
    {x : s.Input} {t : B.Deal x} (h : Pattern c G z a p)

include h in
theorem terminal :
    fullPath (pathAt c z a w) b (Fin.last (count s)) = p w := by
  have eq : RankSep.name (address c z) a.decode (Fin.last (count s)) w =
      RankSep.pack s (cap s) (p w).1 (p w).2 := h.parts w
  apply Prod.ext
  · change RankSep.readSite s (RankSep.name (address c z) a.decode (Fin.last (count s)) w) = _
    rw [eq,RankSep.readSite_pack]
  · refine (f.digit _).trans ?_
    rw [eq,RankSep.pack,Equiv.symm_apply_apply]

include h in
theorem fields (q : Source t G z) (j : Times s) :
    pathAt c z a w j ∈ a.sets v ∧
    (finProdFinEquiv.symm (b.1 j)).1 =
      PublicLabels.number (cap s) (a.sets v) (pathAt c z a w j) := by
  obtain ⟨r,hr⟩ := RankSep.name_real (address_real c z) (q.injective c) h.checked.valid w j
  obtain ⟨hmem,hi⟩ := (RankSep.table_iff s (a.sets v) (a.fits v)).mp ((f.name j).trans hr)
  exact ⟨hmem,by rw [hi,Equiv.symm_apply_apply]; rfl⟩

include h in
theorem rank (q : Source t G z) (j : Times s) :
    (finProdFinEquiv.symm (b.1 j)).1 =
      PublicLabels.number (cap s) (a.sets v) (pathAt c z a w j) := (f.fields h q j).2

end Follows
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
