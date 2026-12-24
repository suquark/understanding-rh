module
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Regroup.Bounds
public import RH.Tensor.Regroup.Wiring

/-! The map H contains the unrotated components before the cut edges are
put back. A vertex of H carries one short letter. Only displayed vertices
carry the corresponding report. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Params
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s}

section
open Separator
variable {V : Type} [Finite V]

def allRows (m : V → Option (Display B)) := (Multiset.tab m).filterMap id

def sites (ms : Multiset (Display B)) (κ : Full s) :=
  PublicLabels.scope (RingHost.near s) (ms.bind Display.requests) κ

def station (ms : Multiset (Display B)) (κ : Full s) (a : Alphabet B) : RingHost.Site s :=
  if h : (sites ms κ).card ≤ cap s then
    RankSep.readSite s (RankSep.table s (pad s) _ h a.name)
  else RingHost.origin s

structure Assembled (c : Code B) (x : s.Input) (H : Map V) (f : V → Alphabet B)
    (p : V → Full s) (m : V → Option (Display B)) : Prop where
  pub : Public x (allRows m)
  loc : ∀ v, Alphabet.Test c (H.env f v)
  row : ∀ v, ∀ u ∈ m v, u.row = f v
  owner : ∀ v, ∀ u ∈ m v, u.part = p v
  vis : ∀ v, (f v).visible → ∃ u, m v = some u
  same : ∀ d, p (H.flip d).1 = p d.1
  group : ∀ v w, p v = p w → (f v).key = (f w).key

theorem mem_allRows {m : V → Option (Display B)} {u : Display B} :
    u ∈ allRows m ↔ ∃ v, m v = some u := by
  simp [allRows,Multiset.mem_filterMap,Multiset.mem_tab]

theorem sent_of_mem {ms : Multiset (Display B)} {u : Display B} (h : u ∈ ms) :
    u.Sent (ms.bind Display.requests) :=
  fun _ hx => Multiset.mem_bind.mpr ⟨u,h,hx⟩

theorem station_of_mem {ms : Multiset (Display B)} {u : Display B} {x : s.Input}
    (h : Public x ms) (hu : u ∈ ms) : station ms u.part u.row = u.site := by
  have sent := sent_of_mem hu
  rw [station,sites,dite_eq_left (sent.short h.ranks)]
  change RankSep.readSite s (sent.dict h.ranks u.row.name) = _
  rw [sent.name h.ranks,RankSep.readSite_pack]

namespace Assembled
variable {c : Code B} {x : s.Input} {H : Map V} {f : V → Alphabet B}
    {p : V → Full s} {m : V → Option (Display B)}
    (h : Assembled c x H f p m)

include h

theorem member {v : V} {u : Display B} (hu : m v = some u) : u.Printed :=
  h.pub.printed u (mem_allRows.mpr ⟨v,hu⟩)

theorem at_site {v : V} {u : Display B} (hu : m v = some u) :
    station (allRows m) (p v) (f v) = u.site := by
  rw [← h.owner v u hu,← h.row v u hu]
  exact station_of_mem h.pub (mem_allRows.mpr ⟨v,hu⟩)

end Assembled
end

/-! A complete record of a proposed regrouping consists of the actual
exterior displays and one configuration at each occupied key. The
auxiliary rows of the public verifier are recovered by its equivalence. -/

def readPin (m : Multiset (Display B)) : s.Pin :=
  if h : ∃ i, ∀ a ∈ m.filterMap Display.head, PublicHead.pin a = i
  then h.choose else (0,false)

theorem Public.pin {m : Multiset (Display B)} {x : s.Input} (h : Public x m) :
    readPin m = h.heads.index := by
  have he := h.heads.uniform
  rw [readPin,dite_eq_left he]
  let a := RingHost.header x h.heads.index (RingHost.origin s)
  have hr : a ∈ m.filterMap Display.head := by
    rw [h.heads.eq]
    exact Multiset.mem_tab.mpr ⟨RingHost.origin s,rfl⟩
  exact (he.choose_spec a hr).symm

/-- A station contains an address and a slot. The header uses the input
bit only at slot zero. Every slot reads the same pin. -/
def stamp (x : s.Input) (m : Multiset (Display B)) (κ : Full s) (a : Alphabet B) : B.Record :=
  let l := station m κ a
  ((l,RingHost.input x l,readPin m),a.tile)

variable (c : Code B)

abbrev Bundles (m : Multiset (Display B)) := Index m → (privateTable c).Cfg (fun _ => false)
abbrev Arrangement := Σ m : Posted B, Bundles c m.val

def Agrees (m : Multiset (Display B)) (u : Bundles c m) : Prop :=
  ∀ k, (u k).rows.bind (tag c) = showAt m k.val

def Admissible (x : s.Input) (z : Arrangement c) : Prop :=
  Public x z.1.val ∧ Agrees c z.1.val z.2

def assembledRows (x : s.Input) (z : Arrangement c) : Multiset B.Record :=
  ∑ k, (z.2 k).rows.map (stamp x z.1.val k.val.1 ∘ pull c)

def Covers (x : s.Input) (t : B.Deal x) (z : Arrangement c) : Prop :=
  Admissible c x z ∧ assembledRows c x z = B.records t

namespace PublicCompiler
variable (P : PublicCompiler B)

def projection : Projection B P.A (privateTable c) where
  pin e := readPin (P.rows e).val
  site e k r := station (P.rows e).val (P.keys e k).val.1 (pull c r)
  tile r := (pull c r).tile
  wt _ := rfl
  fee _ := rfl
  shift e := by
    obtain ⟨x,h⟩ := (P.rows e).property
    rw [P.shift,h.pin]
    exact h.heads.shift_eq

def marks (r : (privateTable c).R) := (tag c r).map P.letters

def index : (Σ e, P.A.Run (privateTable c) e) ≃ Arrangement c :=
  Equiv.sigmaCongr P.rows (fun e => Equiv.arrowCongr (P.keys e) (Equiv.refl _))

theorem assembledRows_eq (x : s.Input) (e) (u : P.A.Run (privateTable c) e) :
    assembledRows c x (index c P ⟨e,u⟩) = (projection c P).rows x e u := by
  refine (Fintype.sum_equiv (P.keys e) _ _ ?_).symm
  intro k
  change (u k).rows.map _ = (u ((P.keys e).symm (P.keys e k))).rows.map _
  rw [Equiv.symm_apply_apply]
  rfl

theorem agrees_iff (x : s.Input) (e) (u : P.A.Run (privateTable c) e) :
    Admissible c x (index c P ⟨e,u⟩) ↔
      P.A.accept x e (fun k => (u k).rows.bind (marks c P)) := by
  refine and_congr (P.check x e).symm ?_
  change (∀ i : Index (P.rows e).val, (u ((P.keys e).symm i)).rows.bind (tag c) =
    showAt (P.rows e).val i.val) ↔ _
  rw [← (P.keys e).forall_congr_right]
  apply forall_congr'
  intro k
  rw [Equiv.symm_apply_apply,P.shown]
  exact ((Multiset.map_injective P.letters.injective).eq_iff (a:=_) (b:=_)).symm.trans
    (by rw [Multiset.map_bind]; rfl)

end PublicCompiler

/-- Only the reconstruction of an unweighted map and the uniqueness
of its subdivision still enter the exact change of grouping. -/
structure Regroup : Prop where
  decode : ∀ (x : s.Input) (z : Arrangement c), Admissible c x z →
    ∃ S : RingHost.Bus.Snapshot B x, Multiset.tab S.f = assembledRows c x z
  encode : ∀ (x : s.Input) (t : B.Deal x), B.Accepted t → ∃! z, Covers c x t z

namespace PublicCompiler
variable (P : PublicCompiler B)

theorem sound (h : Regroup c) : (projection c P).Sound (marks c P) := by
  rintro x ⟨e,u,hp,hg⟩
  obtain ⟨S,eq⟩ := h.decode x (index c P ⟨e,u⟩) ((agrees_iff c P x e u).mpr hp)
  exact ⟨S,eq.trans (assembledRows_eq c P x e u)⟩

theorem unique (h : Regroup c) (x) (t : B.Deal x) (ht : B.Accepted t) :
    ∃! z, (projection c P).Matching x (marks c P) z t := by
  let d := projection c P
  obtain ⟨y,hy,unique⟩ := h.encode x t ht
  obtain ⟨⟨e,u⟩,rfl⟩ := (index c P).surjective y
  have eq := (assembledRows_eq c P x e u).symm.trans hy.2
  have pay : B.gate.Accept (P.A.data.exponent e.val) (bill u) := by
    obtain ⟨shift,cost,_⟩ := d.same x eq
    rw [shift,cost]
    exact ht
  refine ⟨⟨e,u,(agrees_iff c P x e u).mp hy.1,pay⟩,eq,?_⟩
  rintro ⟨e',u',hu',hg'⟩ eq'
  have hidx := (index c P).injective
    (unique (index c P ⟨e',u'⟩) ⟨(agrees_iff c P x e' u').mpr hu',
      (assembledRows_eq c P x e' u').trans eq'⟩)
  obtain ⟨rfl,hu⟩ := Sigma.mk.inj hidx
  cases eq_of_heq hu
  rfl

variable {m q : ℕ}

def finish (U : Kit (RingHost.arity s) (axes Unit q)) (hq : q ≤ s.T)
    (e : Code (bus m s q U)) (P : PublicCompiler (bus m s q U))
    (charge : ∀ r d, |U.charge r d| ≤ (2:ℤ)^s.B 200)
    (cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
        ∑ i, (u.2 i).rows.card ≤ capacity m last s q) (h : Regroup e) :
    Join s m q U :=
  Projection.tally_join U P.A P.valid P.fast hq (privateTable e) (marks e P)
    (fun r => by rw [marks,Multiset.card_map]; exact tag_card e r)
    (table_size e) (fun _ => rfl) (table_count e) (fun r d => charge (pull e r).tile d)
    cap (projection e P) (sound e P h) (unique e P h)

end PublicCompiler
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
