module
public import RH.Tensor.Regroup.Root
public import RH.Tensor.Regroup.Splitting
public import RH.Tensor.Regroup.Assembly
public import RH.Tensor.Regroup.Rotation
import RH.Tactics.Diagonal
public import RH.Tensor.Regroup.Source
public import RH.Tensor.Regroup.Printing

/-! A least cut dart fixes a direction in a nonempty part. Its vertex
is the unique root since the short names are injective within that part.
The other vertices read the same dart. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type}
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B} {p : V → Full s}

namespace Selected
variable [Fintype V] {a : RankSep.Record s V} {f : V → Alphabet B}
  (h : Selected c G z a p f) (q : Source t G z)
include h q

theorem inputs (κ : Full s) (ne : Nonempty {v // p v = κ}) :
    GroupInput c ((G.cut p).induce (p · = κ)) (f ∘ Subtype.val) := by
  obtain ⟨⟨x,rfl⟩⟩ := ne
  let W := {v // p v = p x}
  have same (v : W) : (f v.val).anchor = (f x).anchor := h.same_anchor v.property
  have dir (v : W) : (f v.val).dir = (f x).dir := congrArg Prod.snd (same v)
  have mark (v : W) : (f v.val).root = some 0 ↔ (f v.val).name = (f x).anchor.1 := by
    simp [Alphabet.root,same]
  obtain ⟨w,hw,exit,ew⟩ := h.anchor_cut x
  refine ⟨(f x).dir,dir,h.toPattern.connected q _,?_,?_,?_,h.toPattern.small q _⟩
  · refine ⟨⟨w,hw⟩,(mark _).mpr ew,?_⟩
    intro v hv
    exact Subtype.ext (h.names q v.val w (v.property.trans hw.symm)
      (((mark v).mp hv).trans ew.symm))
  · intro v hv
    have name : (f v.val).name = (f v.val).anchor.1 := by
      by_contra hn
      exact hv (ite_eq_right hn)
    have sameName : v.val = w := h.names q v.val w (v.property.trans hw.symm)
      (name.trans ((congrArg Prod.fst (same v)).trans ew.symm))
    rw [G.cut_induce]
    apply G.induce_flip_of_neg
    change p (G.flip (v.val,(f x).dir)).1 ≠ p x
    rw [sameName,← hw] -- keep the chosen direction fixed below
    exact Ne.symm exit
  · intro v
    rw [JoinMap.induce_env p (G.cut_key p)]
    exact h.test q _

theorem lift :
    ∃! r : V → (privateTable c).R,
      (∀ v, pull c (r v) = f v) ∧ GroupMaps c p r (G.cut p) :=
  groups_lift c p (G.cut p) f (G.cut_key p) (h.inputs q)
end Selected

theorem Displays.bad_of_display [Finite V]
    {M : Multiset (Display B)} {m : V → Option (Display B)}
    {r : V → (privateTable c).R} (d : Displays c p r M m)
    (g : GroupMaps c p r (G.cut p)) {v : V} {u : Display B}
    (hu : m v = some u) (bad : u.bad = true) :
    ¬ (G.induce (p · = p v)).Disk [] := by
  let w : {z // p z = p v} := ⟨v,rfl⟩
  rcases (g.part (p v) ⟨w⟩).2.2 with ⟨_,left,_⟩|⟨fail,_⟩
  · have eq := (d.letter v u hu).trans (left w)
    simp [Display.bad,eq] at bad
  · rw [G.cut_induce] at fail
    exact fail

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Every displayed vertex has a header terminal, an outgoing cut dart,
or belongs to a non-disk part. These three sets may overlap. Counting
their union from above does not require distinct public letters. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Params
open scoped Classical
set_option exponentiation.threshold 6000
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V I : Type} [Finite V] [Finite I]

theorem displayed_card {α : Type} (m : V → Option α) :
    ((Multiset.tab m).filterMap id).card = Nat.card {v // m v ≠ none} := by
  have h (l : Multiset (Option α)) :
      (l.filterMap id).card = (l.filter (fun a => a ≠ none)).card := by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a l ih => cases a <;> simp [ih]
  rw [h, Multiset.filter_tab, Multiset.card_tab]

theorem early_card (t : B.Deal x) (r : V → B.Record) (old : Multiset.tab r = B.records t) :
    Nat.card {v // PublicHead.need B (r v) ≠ none} = s.N * s.L * RingHost.headerLen s := by
  rw [← displayed_card (fun v => PublicHead.need B (r v)), ← Multiset.map_tab r (PublicHead.need B),
    Multiset.filterMap_map, old, Function.id_comp]
  exact PublicHead.requests_card (PublicHead.checked_deal B t)

omit [Finite I] in
theorem display_cover (r : V → B.Record) (m : V → Option (Display B)) (G : Map V) (p : V → I)
    (shown : ∀ v, m v ≠ none → (∃ a, B.kit.terminal (r v).2 = some (RingHost.early s a)) ∨
      (∃ i, G.crosses p (v,i)) ∨ ¬(G.induce (p · = p v)).Disk []) :
    (allRows m).card ≤ Nat.card {v // PublicHead.need B (r v) ≠ none} + G.cross p +
      Nat.card {v // ¬(G.induce (p · = p v)).Disk []} := by
  let A := {v // PublicHead.need B (r v) ≠ none}
  let C := {d : Dart V // G.crosses p d}
  let D := {v // ¬(G.induce (p · = p v)).Disk []}
  let forget : (A ⊕ C) ⊕ D → V := Sum.elim (Sum.elim Subtype.val (fun d => d.val.1)) Subtype.val
  have cover (v : {v // m v ≠ none}) : ∃ a, forget a = v.val := by
    rcases shown v v.property with ⟨j,hj⟩|⟨i,hi⟩|hd
    · have keep : PublicHead.need B (r v) ≠ none := by
        rw [show PublicHead.need B (r v) = some ((r v).1.1,j,B.kit.bit (r v).2) from
          (PublicHead.need_iff B).mpr ⟨hj,rfl,rfl⟩]
        simp
      exact ⟨.inl (.inl ⟨v,keep⟩),rfl⟩
    · exact ⟨.inl (.inr ⟨(v,i),hi⟩),rfl⟩
    · exact ⟨.inr ⟨v,hd⟩,rfl⟩
  choose put back using cover
  rw [allRows,displayed_card]
  refine (Nat.card_le_card_of_injective put (fun a b h =>
    Subtype.ext ((back a).symm.trans ((congrArg forget h).trans (back b))))).trans ?_
  rw [Nat.card_sum,Nat.card_sum]
  exact le_rfl

theorem short_of_records (t : B.Deal x) (r : V → B.Record) (m : V → Option (Display B))
    (G : Map V) (p : V → I) (old : Multiset.tab r = B.records t)
    (shown : ∀ v, m v ≠ none → (∃ a, B.kit.terminal (r v).2 = some (RingHost.early s a)) ∨
      (∃ i, G.crosses p (v,i)) ∨ ¬(G.induce (p · = p v)).Disk [])
    (limited : G.Limited (s.N*s.L)) (small : ∀ i, Nat.card {v // p v = i} ≤ s.mesoSize)
    (cross : G.cross p ≤ s.N*s.B (peak - 3*gap/2)) :
    (allRows m).card ≤ terminals posts s := by
  have h := display_cover r m G p shown
  rw [early_card t r old] at h
  exact h.trans ((Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (s.N*s.L) (RingHost.header_len s)) cross)
    (limited.nondisk_vertices p _ small)).trans (by diag_bound s))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! A visible letter accounts for either a header terminal or a cut
dart. Marking terminal zero adds no row to the header count. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Params
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record}

theorem Source.short (h : Source t G z) (m : V → Option (Display B)) (p : V → Full s)
    (small : ∀ i, Nat.card {v // p v = i} ≤ s.mesoSize)
    (cross : G.cross p ≤ s.N*s.B (peak - 3*gap/2))
    (printed : ∀ v u, m v = some u → u.Printed)
    (bad : ∀ v u, m v = some u → u.bad → ¬(G.induce (p · = p v)).Disk [])
    (cut : ∀ v u, m v = some u → ∀ i, u.row.crosses i → G.crosses p (v,i))
    (tile : ∀ v u, m v = some u → u.row.tile = (z v).2) :
    (allRows m).card ≤ terminals posts s := by
  refine short_of_records t z m G p h.old ?_ h.limited small cross
  intro v hv
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hv
  rw [← tile v u hu]
  rcases (printed v u hu).shown with b|mark|early|⟨i,hi⟩
  · exact .inr (.inr (bad v u hu b))
  · exact .inl ⟨PublicHead.zero s,(B.marked_iff _).mp mark⟩
  · exact .inl early
  · exact .inr (.inl ⟨i,cut v u hu i hi⟩)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Produce a complete proposal from an old deal. The count uses the
actual visible vertices, not one copy per possible header or cable. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {a : RankSep.Record s V} {p : V → Full s} {r : V → (privateTable c).R}

namespace Selected
variable (h : Selected c G z a p (pull c ∘ r)) (q : Source t G z)
local notation "M" => publish c G z a p r
local notation "Y" => allRows M
include h q

theorem headers :
    PublicHead.Checked x ((Y).filterMap Display.head) ((Y).filterMap Display.need) ∧
      readPin (Y) = t.1.1 := by
  apply checked_of_records t z M q.old
  · intro v showIt
    apply h.displays.vis v
    rw [←h.tile v] at showIt
    exact showIt.imp_right Or.inl
  · intro v u e
    obtain ⟨rfl,_⟩ := published e
    exact ⟨pathAt_zero c z a v,h.tile v,h.stamp_marked v⟩

theorem public_rows (g : GroupMaps c p r (G.cut p)) : Public x (Y) := by
  refine ⟨?_,?_,h.displays.main g,h.displays.roots g (h.names q),h.ranks q,
    (h.headers q).1,h.balance q,h.displays.balanced g⟩
  · intro u hu
    obtain ⟨v,hv⟩ := mem_allRows.mp hu
    exact h.printed q v u hv
  · refine q.short M p (h.toPattern.small q) (h.toPattern.cross q) (h.printed q)
      (fun _ _ e => h.displays.bad_of_display g e) ?_ ?_
    · exact fun _ u e i hi => Ne.symm ((h.emitted u e i).mp hi)
    · intro v u e
      rw [h.displays.row _ _ e]
      exact h.tile _

theorem local_station (v : V) : station (Y) (p v) (pull c (r v)) = places z v := by
  have input : RankInput G p M (places z) (pathAt c z a) := by
    refine h.toPattern.rankInput q h.displays.owner ?_ ?_ h.cross_report
    · intro i u e
      obtain ⟨rfl,_⟩ := published e
      rfl
    · intro i u e j
      obtain ⟨rfl,_⟩ := published e
      rfl
  have hs : sites (Y) (p v) = a.sets v := h.toPattern.scope_at input v
  unfold station
  simp only [hs,dite_eq_left (a.fits v)]
  rw [show (pull c (r v)).name = _ from h.name v]
  change RankSep.readSite s (a.full v).1.1 = _
  rw [h.checked.vertex,address,packed,RankSep.pack]
  exact RankSep.readSite_pack s _ _

theorem stamp_back (v : V) : stamp x (Y) (p v) (pull c (r v)) = z v := by
  unfold stamp
  rw [h.local_station q, (h.headers q).2]
  exact Prod.ext (q.header v).symm (h.tile _)

theorem encode (g : GroupMaps c p r (G.cut p)) : ∃ w, Covers c x t w := by
  obtain ⟨w,⟨_,ok,_,eq⟩,_⟩ := h.displays.assemble_rows (h.public_rows q g) g
  exact ⟨w,ok,eq.trans ((congrArg Multiset.tab (funext (h.stamp_back q))).trans q.old)⟩

end Selected

theorem Source.encode (q : Source t G z) (c : Code B) : ∃ w, Covers c x t w := by
  obtain ⟨a,p,ap⟩ := q.pattern c
  obtain ⟨f,h⟩ := ap.select q
  obtain ⟨r,e,g⟩ := (h.lift q).exists
  have same : pull c ∘ r = f := funext e
  subst f
  exact h.encode q g

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
