module
public import RH.Tensor.Regroup.Bounds
public import RH.Tensor.Regroup.Assembly

/-! Reversing the public tokens supplies exactly the peer field missing
at a cut. Internal peer fields are checked in the common local order. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {r : Multiset (Ask s)} {i j : Port}

abbrev Order (s : Scale) := Fin (localSize s) ↪o Fin (size s)

def Matches (e f : Order s) (a b : Alphabet B) (i j : Port) : Prop :=
  (RankSep.expand e a.note).2 i = RankSep.peer (rate s) (RankSep.entry e a.current)
    (RankSep.entry f b.current,j)

theorem internal {e f : Order s} {a b : Alphabet B} (same : e = f)
    (near : a.Near i b j) (no : ¬ a.crosses i) : Matches e f a b i j := by
  subst f
  have atPort : a.note.2 i = .inl (b.current,j) := by
    have h := near.2.2
    cases h' : a.note.2 i with
    | inl z =>
      rw [h'] at h
      exact congrArg Sum.inl h.1
    | inr z => exact (no ⟨_,h'⟩).elim
  have eq : RankSep.last (RankSep.entry e b.current) =
      RankSep.last (RankSep.entry e a.current) := by
    rw [RankSep.last,RankSep.last,RankSep.before,RankSep.before]
    exact congrArg e near.2.1.symm
  unfold Matches RankSep.expand
  simp only [atPort,RankSep.peer,eq,↓reduceIte]
  rfl

namespace Display.Sent
variable {u v : Display B}

theorem terminal (hu : u.Sent r) (h : PublicLabels.Honest (RingHost.near s) r) :
    RankSep.last (RankSep.entry (hu.dict h) u.row.current) = packed u.part :=
  (RankSep.before (hu.dict h) _ _).trans (hu.key h)

theorem opposite (hu : u.Sent r) (hv : v.Sent r) (h : PublicLabels.Honest (RingHost.near s) r)
    (pair : u.there i = v.here j) :
    RankSep.raise (hu.dict h) (rate s) (u.row.incoming i) =
      RankSep.history (rate s) (RankSep.entry (hv.dict h) v.row.current) := by
  rw [RankSep.history_entry]
  have names : (u.there i).2.1 = v.ownName := congrArg (fun z : Token B => z.2.1) pair
  have loads : (u.row.incoming i).2 = v.selfPath.2 :=
    congrArg (fun z : Token B => z.2.2) pair
  refine Prod.ext (funext fun k => ?_) (funext fun k => Fin.ext ?_)
  · exact (hu.other_name h i k).trans
      ((congrArg packed (congrFun names k)).trans (hv.own_name h k).symm)
  · exact congrArg (@Fin.val (rate s*(4*localSize s)+localSize s+1)) (congrFun loads k)

theorem external (hu : u.Sent r) (hv : v.Sent r) (h : PublicLabels.Honest (RingHost.near s) r)
    (showing : u.Printed) (cross : u.row.crosses i) (pair : u.there i = v.here j) :
    Matches (hu.dict h) (hv.dict h) u.row v.row i j := by
  have diff := (showing.used i cross).2
  rw [pair] at diff
  have old : v.part ≠ u.part := diff
  have ne : RankSep.last (RankSep.entry (hv.dict h) v.row.current) ≠
      RankSep.last (RankSep.entry (hu.dict h) u.row.current) := by
    rw [hu.terminal h,hv.terminal h]
    exact packed_injective.ne old
  have eq := hu.opposite hv h pair
  obtain ⟨y,hy⟩ := cross
  rw [Alphabet.incoming,hy] at eq
  unfold Matches
  rw [RankSep.peer,ite_eq_right ne]
  change Sum.map _ _ (u.row.note.2 i) = _
  rw [hy,Sum.map_inr]
  exact congrArg Sum.inr eq

end Display.Sent

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! After public and private edges have been matched, the long labels
are forced by the private packet centres. This implication is independent
of the size or uniqueness of the restored graph. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator Function
local instance localRankSepMatch11 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Fintype V]

def recovered (f : V → Alphabet B) (S : V → Finset (RingHost.Site s))
    (hs : ∀ v, (S v).card ≤ cap s) : RankSep.Record s V :=
  ⟨S, hs, fun v => (f v).note⟩

def original (c : Code B) (f : V → Alphabet B) (site : V → RingHost.Site s) (v : V) :=
  RankSep.pack s (cap s) (site v) (c (f v).tile)

structure Aligned (G : Map V) (c : Code B) (f : V → Alphabet B) (site : V → RingHost.Site s)
    (S : V → Finset (RingHost.Site s)) (hs : ∀ v, (S v).card ≤ cap s) : Prop where
  good (v) : RankSep.accepts (f v).note
  digits (v) : (f v).name = finProdFinEquiv ((f v).rank,c (f v).tile)
  mem (v) : site v ∈ S v
  rank (v) : (f v).rank = PublicLabels.number (cap s) (S v) (site v)
  edge (v) (i : Port) :
    Matches (RankSep.table s (pad s) (S v) (hs v))
      (RankSep.table s (pad s) (S (G.flip (v,i)).1) (hs (G.flip (v,i)).1))
      (f v) (f (G.flip (v,i)).1) i (G.flip (v,i)).2

namespace Aligned
variable {G : Map V} {c : Code B} {f : V → Alphabet B} {site : V → RingHost.Site s}
    {S : V → Finset (RingHost.Site s)} {hs : ∀ v, (S v).card ≤ cap s} (h : Aligned G c f site S hs)
include h

omit [Fintype V] in
theorem self (v : V) :
    ((recovered f S hs).full v).1.1 = original c f site v := by
  change RankSep.table s (pad s) (S v) (hs v) (f v).name = _
  rw [h.digits v,h.rank v]
  exact RankSep.table_lookup s _ _ (h.mem v) _

omit [Fintype V] in
theorem entry_eq (v : V) :
    RankSep.entry (RankSep.table s (pad s) (S v) (hs v)) (f v).current =
      (original c f site v,(recovered f S hs).decode v) :=
  Prod.ext (h.self v) rfl

omit [Fintype V] in
theorem full_eq (v : V) :
    (recovered f S hs).full v =
      RankSep.report (rate s) G (original c f site) (recovered f S hs).decode v := by
  refine Prod.ext (h.entry_eq v) (funext fun i => ?_)
  have eq := h.edge v i
  unfold Matches at eq
  rw [h.entry_eq v, h.entry_eq (G.flip (v,i)).1] at eq
  exact eq

omit [Fintype V] in
theorem valid : Valid G (original c f site) (rate s) (recovered f S hs).decode :=
  RankSep.valid_of_packets (recovered f S hs).names (fun v => (f v).note)
    h.good h.full_eq

omit [Fintype V] in
theorem leader (v : V) :
    RankSep.table s (pad s) (S v) (hs v) (f v).key =
      RankSep.part (original c f site) (recovered f S hs).decode v := by
  rw [Alphabet.key,RankSep.last,← RankSep.before,h.entry_eq]
  rfl

theorem checked
    (scope : ∀ v, S v =
      RankSep.needed s G (original c f site) (recovered f S hs).decode site v) :
    (recovered f S hs).Checked G (original c f site) site :=
  ⟨h.good,h.self,fun v i => congrFun (congrArg Prod.snd (h.full_eq v)) i,scope⟩

end Aligned

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! For each rank, retain the actual public block name as well as its
private number. This identifies the public dictionary of every hidden
vertex before any global names have been proved distinct. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator JoinMap
local instance localRankSepVisible11 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {c : Code B} {x : s.Input} {H : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}

theorem same_station (ms : Multiset (Display B)) (κ : Full s)
    {a b : Alphabet B} (eq : a.rank = b.rank) : station ms κ a = station ms κ b := by
  unfold station
  split
  · unfold RankSep.readSite RankSep.table
    simp only [RankSep.high]
    unfold Alphabet.rank at eq
    simp only [eq]
  · rfl

namespace Assembled
variable (h : Assembled c x H f p m)
include h

theorem visible_owner (v : V) :
    ∃ w, p w = p v ∧ (f w).rank = (f v).rank ∧ (f w).file = (f v).file ∧ (f w).visible := by
  let Z (w : V) := p w = p v ∧ (f w).rank = (f v).rank ∧ (f w).file = (f v).file
  by_contra neg
  have no (w : V) (hw : Z w) : ¬(f w).visible :=
    fun a => neg ⟨w,hw.1,hw.2.1,hw.2.2,a⟩
  have closed : Closed B H (Alphabet.tile ∘ f) Z := by
    intro d hd
    have nc : ¬ (f d.1).crosses d.2 :=
      fun a => no _ hd (.inr (.inr ⟨_,a⟩))
    rcases unmarked_link H f h.loc d nc with ⟨internal,rank,file⟩|⟨_,bridge,_⟩
    · exact .inl ⟨internal.2,(h.same d).trans hd.1,rank.trans hd.2.1,file.trans hd.2.2⟩
    · exact .inr bridge.2.2
  obtain ⟨w,hw,marked⟩ := (panel_size B H (Alphabet.tile ∘ f) Z ⟨v,rfl,rfl,rfl⟩
    (fun w _ hw _ z _ => (no w hw (.inl z)).elim) closed).1
  exact no _ hw (.inl marked)

theorem representative (v : V) :
    ∃ u ∈ allRows m, u.part = p v ∧ u.site = station (allRows m) (p v) (f v) ∧
      u.row.rank = (f v).rank ∧ u.row.file = (f v).file := by
  obtain ⟨w,eq,r,l,ok⟩ := h.visible_owner v
  obtain ⟨u,e⟩ := h.vis w ok
  refine ⟨u,mem_allRows.mpr ⟨w,e⟩,(h.owner _ _ e).trans eq,?_,
    (congrArg Alphabet.rank (h.row _ _ e)).trans r,(congrArg Alphabet.file (h.row _ _ e)).trans l⟩
  rw [← h.at_site e,eq]
  exact same_station _ _ r

theorem short (v : V) : (sites (allRows m) (p v)).card ≤ cap s := by
  obtain ⟨u,hu,e,_⟩ := h.representative v
  rw [←e]
  exact (sent_of_mem hu).short h.pub.ranks

theorem inside (v : V) : station (allRows m) (p v) (f v) ∈ sites (allRows m) (p v) := by
  obtain ⟨u,hu,e,a,_⟩ := h.representative v
  rw [←a,←e]
  exact (sent_of_mem hu).site_mem

theorem rank (v : V) : (f v).rank = PublicLabels.number (cap s) (sites (allRows m) (p v))
    (station (allRows m) (p v) (f v)) := by
  obtain ⟨u,hu,e,a,b,_⟩ := h.representative v
  rw [←a,←e,←b]
  exact (sent_of_mem hu).rank h.pub.ranks

theorem file (v : V) : (f v).file =
    fun j => PublicLabels.number (cap s) (sites (allRows m) (p v))
      (RingHost.near s (station (allRows m) (p v) (f v)) j) := by
  obtain ⟨u,hu,e,a,_,b⟩ := h.representative v
  rw [←a,←e,←b]
  exact (sent_of_mem hu).file h.pub.ranks

theorem neighbor (v : V) (j : RingHost.Dir) :
    RingHost.near s (station (allRows m) (p v) (f v)) j ∈ sites (allRows m) (p v) := by
  obtain ⟨u,hu,e,a,_⟩ := h.representative v
  rw [←a,←e]
  exact (PublicLabels.mem_scope _).mpr (.inr ⟨_,(sent_of_mem hu).active,rfl,j,rfl⟩)

end Assembled
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The restored map uses internal ordered pairs of labels and public
cut tokens in exactly the two cases of the separator report. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator JoinMap
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {c : Code B} {x : s.Input} {H G : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}

abbrev Restored (H G : Map V) (f : V → Alphabet B) (m : V → Option (Display B)) :=
  Restores H G (markedPort ∘ onDart f) (sent f m) (got f m)

namespace Assembled
variable (h : Assembled c x H f p m)
  (res : Restored H G f m)

include h
theorem raised {v : V} {u : Display B} (hu : m v = some u) :
    (sent_of_mem (mem_allRows.mpr ⟨v,hu⟩)).dict h.pub.ranks =
      RankSep.table s (pad s) _ (h.short v) := by
  have hk := h.owner v u hu
  have he : PublicLabels.scope (RingHost.near s) ((allRows m).bind Display.requests) u.part =
      sites (allRows m) (p v) := by rw [hk]; rfl
  unfold Display.Sent.dict
  simp only [he]

include res in
theorem tokens (d : Dart V) (hd : (f d.1).crosses d.2) :
    ∃ u w, m d.1 = some u ∧ m (G.flip d).1 = some w ∧
      u.row.crosses d.2 ∧ u.there d.2 = w.here (G.flip d).2 := by
  obtain ⟨u,hu⟩ := h.vis d.1 (.inr (.inr ⟨d.2,hd⟩))
  have hc : markedPort (onDart f d) := hd
  obtain ⟨w,hw⟩ := h.vis (G.flip d).1 (.inr (.inr ⟨(G.flip d).2,res.outside d hc⟩))
  have here := res.peer d hc
  rw [sent_eq f m _ hw,got_eq f m _ hu] at here
  exact ⟨u,w,hu,hw,by rw [h.row _ _ hu]; exact hd,here.symm⟩

include res in
theorem matching (v : V) (i : Port) :
    Matches (RankSep.table s (pad s) _ (h.short v))
      (RankSep.table s (pad s) _ (h.short (G.flip (v,i)).1)) (f v) (f (G.flip (v,i)).1) i (G.flip (v,i)).2 := by
  by_cases cross : (f v).crosses i
  · obtain ⟨u,w,hu,hw,hc,hw'⟩ := h.tokens res (v,i) cross
    have ok := Display.Sent.external (sent_of_mem (mem_allRows.mpr ⟨v,hu⟩))
      (sent_of_mem (mem_allRows.mpr ⟨(G.flip (v,i)).1,hw⟩))
      h.pub.ranks (h.member hu) hc hw'
    rw [h.raised hu,h.raised hw,h.row _ _ hu,h.row _ _ hw] at ok
    exact ok
  · rw [res.inside (v,i) cross]
    refine internal ?_ ((h.loc v).2.2.2 i) cross
    simp only [h.same (v,i)]

include res in
theorem aligned :
    Aligned G c f (fun v => station (allRows m) (p v) (f v))
      (fun v => sites (allRows m) (p v)) h.short :=
  ⟨fun v => (h.loc v).2.1,fun v => (h.loc v).1,h.inside,h.rank,h.matching res⟩

end Assembled
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Recover the geographical name in every displayed history from the
same short certificate. The argument uses no distinguished long label
apart from the station ranks already supplied in the display. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator JoinMap
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {c : Code B} {x : s.Input} {H G : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}

def pointOf (f : V → Alphabet B) (p : V → Full s) (m : V → Option (Display B)) (v : V) :=
  station (allRows m) (p v) (f v)

def originOf (c : Code B) (f : V → Alphabet B) (p : V → Full s)
    (m : V → Option (Display B)) := original c f (pointOf f p m)

namespace Assembled
variable (h : Assembled c x H f p m)
  (res : Restored H G f m)

def data := recovered f (fun v => sites (allRows m) (p v)) h.short
def trace := RankSep.traceOf s (originOf c f p m) h.data.decode

theorem sent_at {v : V} {u : Display B} (hu : m v = some u) :
    u.Sent ((allRows m).bind Display.requests) :=
  sent_of_mem (mem_allRows.mpr ⟨v,hu⟩)

theorem point_real (v) :
    ∃ a : Fin (pad s), originOf c f p m v = RankSep.pack s (cap s) (pointOf f p m v) a :=
  ⟨c (f v).tile,rfl⟩

include h
include res in
theorem part_eq (v : V) :
    RankSep.part (originOf c f p m) h.data.decode v = packed (p v) := by
  obtain ⟨w,hp,_,_,vis⟩ := h.visible_owner v
  obtain ⟨u,hu⟩ := h.vis w vis
  have key := (sent_at hu).key h.pub.ranks
  rw [h.raised hu,h.row _ _ hu,h.group w v hp,h.owner _ _ hu] at key
  apply ((h.aligned res).leader v).symm.trans
  simp only [hp,packed] at key ⊢
  exact key

include res in
theorem part_iff {v w : V} :
    RankSep.part (originOf c f p m) h.data.decode v =
      RankSep.part (originOf c f p m) h.data.decode w ↔ p v = p w := by
  rw [h.part_eq res,h.part_eq res,packed_injective.eq_iff]

include res in
theorem track {v : V} {u : Display B} (hu : m v = some u) (j : Times s) :
    h.trace v j = u.own j := by
  have key := (sent_at hu).own_name h.pub.ranks j
  have eq : RankSep.table s (pad s) _ (h.short v)
      ((RankSep.history (rate s) (f v).current).1 j) = packed (u.ownName j) := by
    rw [←h.row _ _ hu,←h.raised hu]
    exact key
  have id : RankSep.name (originOf c f p m) h.data.decode j v = packed (u.ownName j) := by
    exact ((congrArg (Separator.before j) (h.aligned res |>.entry_eq v).symm).trans
      (RankSep.before _ j _)).trans eq
  unfold trace RankSep.traceOf
  rw [id,packed,RankSep.readSite_pack]
  rfl

include res in
theorem opposite_track {v : V} {u : Display B} (hu : m v = some u)
    {i : Port} (hc : (f v).crosses i) (j : Times s) :
    h.trace (G.flip (v,i)).1 j = u.other i j := by
  obtain ⟨w,hw⟩ := h.vis (G.flip (v,i)).1 (.inr (.inr ⟨_,res.outside (v,i) hc⟩))
  have pair := res.peer (v,i) hc
  rw [sent_eq f m _ hw,got_eq f m _ hu] at pair
  exact (h.track res hw j).trans (congrArg (fun z : Token B => (z.2.1 j).1) pair)

include res in
theorem cross_iff (v : V) (i : Port) :
    (f v).crosses i ↔ p (G.flip (v,i)).1 ≠ p v := by
  constructor
  · intro hd
    obtain ⟨u,w,hu,hw,hc,eq⟩ := h.tokens res (v,i) hd
    rw [←h.owner _ _ hw,←h.owner _ _ hu]
    exact (physical_of_match (h.member hu) hc eq.symm).2
  · intro hn
    by_contra no
    exact hn ((congrArg (fun d => p d.1) (res.inside (v,i) no)).trans (h.same (v,i)))

end Assembled

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! No unrequested names in the public list. The two sides of a cut use
the original and remote tracks. All remaining track slots just repeat
the local one. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V]
    {c : Code B} {x : s.Input} {H : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}
    {z : Ask s} {u : Display B}

theorem Display.request_cases (hz : z ∈ u.requests) :
    z = Sum.inr (u.claim u.site u.row.name,u.row.file) ∨
    (∃ j, z = Sum.inl (u.claim (u.own j) (u.selfPath.1 j))) ∨
    ∃ i j, z = Sum.inl (u.claim (u.other i j) ((u.row.incoming i).1 j)) := by
  rw [requests,Multiset.mem_add,Multiset.mem_add] at hz
  rcases hz with (h|h)|h
  · exact .inl (Multiset.mem_singleton.mp h)
  · obtain ⟨j,eq⟩ := Multiset.mem_tab.mp h
    exact .inr (.inl ⟨j,eq.symm⟩)
  · obtain ⟨⟨i,j⟩,eq⟩ := Multiset.mem_tab.mp h
    exact .inr (.inr ⟨i,j,eq.symm⟩)

theorem Display.local_or_peer (hu : u.Printed) (hz : z ∈ u.requests) :
    (PublicLabels.basic z).1 = u.part ∧
      ((∃ j, u.own j = (PublicLabels.basic z).2.2.2) ∨
       ∃ i j, u.row.crosses i ∧ u.other i j = (PublicLabels.basic z).2.2.2) := by
  rcases Display.request_cases hz with rfl|⟨j,rfl⟩|⟨i,j,rfl⟩
  · exact ⟨rfl,.inl ⟨0,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨j,rfl⟩⟩
  · by_cases hc : u.row.crosses i
    · exact ⟨rfl,.inr ⟨i,j,hc,rfl⟩⟩
    · exact ⟨rfl,.inl ⟨j,(congrFun (hu.unused i hc).1 j).symm⟩⟩

theorem Display.active_eq {w : PublicLabels.Pair (Full s) (RingHost.Site s) (cap s)}
    (hz : z ∈ u.requests) (a : PublicLabels.active z = some w) :
    w = (u.claim u.site u.row.name,u.row.file) := by
  rcases Display.request_cases hz with rfl|⟨j,rfl⟩|⟨i,j,rfl⟩
  · exact (Option.some.inj a).symm
  · cases a
  · cases a

namespace Assembled
variable (h : Assembled c x H f p m)
include h
theorem support {a : Full s} {y : RingHost.Site s} (hy : y ∈ sites (allRows m) a) :
    ∃ v u, m v = some u ∧ p v = a ∧
      ((∃ j, u.own j = y) ∨ (∃ i j, (f v).crosses i ∧ u.other i j = y) ∨
        ∃ j, RingHost.near s u.site j = y) := by
  rcases (PublicLabels.mem_scope _).mp hy with ⟨k,i,hc⟩|⟨w,hw,eq,j,hj⟩
  · obtain ⟨z,hz,eq⟩ := Multiset.mem_map.mp hc
    obtain ⟨u,hu,hz⟩ := Multiset.mem_bind.mp hz
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    obtain ⟨own,which⟩ := Display.local_or_peer (h.member hv) hz
    rw [eq] at own which
    refine ⟨v,u,hv,(h.owner v u hv).symm.trans own.symm,?_⟩
    rw [←h.row v u hv]
    exact which.imp_right Or.inl
  · obtain ⟨z,hz,hz'⟩ := (Multiset.mem_filterMap ..).mp hw
    obtain ⟨u,hu,hz⟩ := Multiset.mem_bind.mp hz
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    obtain rfl := Display.active_eq hz hz'
    exact ⟨v,u,hv,(h.owner v u hv).symm.trans eq,.inr (.inr ⟨j,hj⟩)⟩

end Assembled
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Actual displayed public sets coincide with the canonical station
sets of the restored graph. Only here, after the local table has been
read, is injectivity of the complete vertex names used. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
open Separator Function
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Fintype V]
    {c : Code B} {x : s.Input} {H G : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}
    (h : Assembled c x H f p m) (res : Restored H G f m)

def region (h : Assembled c x H f p m) (_r : Restored H G f m) (v : V) :=
  RankSep.needed s G (originOf c f p m) h.data.decode (pointOf f p m) v

include h res

theorem region_sub (v : V) : h.region res v ⊆ sites (allRows m) (p v) := by
  intro y hy
  rcases (RankSep.mem_regionSites ..).mp hy with ⟨w,hp,rfl⟩|⟨w,hp,j,rfl⟩|⟨w,hp,i,ne,j,hj⟩
  · rw [←(h.part_iff res).mp hp]
    exact h.inside w
  · rw [←(h.part_iff res).mp hp]
    exact h.neighbor w j
  · have hc := (h.cross_iff res w i).mpr (fun he => ne ((h.part_iff res).mpr he))
    obtain ⟨u,hu⟩ := h.vis w (.inr (.inr ⟨_,hc⟩))
    have ku : u.part = p v := (h.owner _ _ hu).trans ((h.part_iff res).mp hp)
    rw [←ku]
    subst y
    rw [show RankSep.traceOf s (originOf c f p m) h.data.decode (G.flip (w,i)).1 j = _
      from h.opposite_track res hu hc j]
    exact (PublicLabels.mem_scope _).mpr (.inl ⟨_,_,(sent_at hu).remote i j⟩)

theorem sub_region (hn : Injective (originOf c f p m)) (v : V) :
    sites (allRows m) (p v) ⊆ h.region res v := by
  intro y hy
  obtain ⟨w,u,hu,hp,cases⟩ := h.support hy
  have same := (h.part_iff res).mpr hp
  refine (RankSep.mem_regionSites ..).mpr ?_
  rcases cases with ⟨j,rfl⟩|⟨i,j,hc,rfl⟩|⟨j,rfl⟩
  · have valid : Valid G (originOf c f p m) (rate s) h.data.decode := (h.aligned res).valid
    obtain ⟨k,hk,atSite⟩ := RankSep.name_site point_real hn valid w j
    exact .inl ⟨k,hk.trans same,atSite.trans (h.track res hu j)⟩
  · have ne := (h.cross_iff res w i).mp hc
    exact .inr (.inr ⟨w,same,i,fun he => ne ((h.part_iff res).mp he),j,
      h.opposite_track res hu hc j⟩)
  · exact .inr (.inl ⟨w,same,j,congrArg (fun a => RingHost.near s a j) (h.at_site hu)⟩)

theorem exact_sites (hn : Injective (originOf c f p m)) (v : V) :
    sites (allRows m) (p v) = h.region res v :=
  Finset.Subset.antisymm (h.sub_region res hn v) (h.region_sub res v)

theorem rank_checked (hn : Injective (originOf c f p m)) :
    h.data.Checked G (originOf c f p m) (pointOf f p m) :=
  (h.aligned res).checked (h.exact_sites res hn)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Assembled
end
end
