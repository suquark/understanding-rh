-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Tensor.Regroup.Source
public import RH.Tensor.Regroup.Collect

/-! Root a nonempty part at its least outgoing dart, ordered first by
the name in that part and then by port number. A station is larger
than one part. Hence every part has an outgoing dart. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
local instance localJoinAnchor13 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
  {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
  {a : RankSep.Record s V} {p : V → Full s} {v w : V} {f : V → Alphabet B}

def shortDart (a : RankSep.Record s V) (d : Dart V) : Dart (Fin (localSize s)) :=
  ((a.posts d.1).1.1,d.2)

structure Minimum (G : Map V) (p : V → Full s) (a : RankSep.Record s V)
    (v : V) (k : Dart (Fin (localSize s))) : Prop where
  occurs : ∃ d, p d.1 = p v ∧ G.crosses p d ∧ shortDart a d = k
  least : ∀ d, p d.1 = p v → G.crosses p d → toLex k ≤ toLex (shortDart a d)

omit [Fintype V] in
theorem Minimum.agree {k k'} (a₁ : Minimum G p a v k) (a₂ : Minimum G p a w k')
    (same : p v = p w) : k = k' := by
  obtain ⟨d,hd,hc,rfl⟩ := a₁.occurs
  obtain ⟨e,he,hf,rfl⟩ := a₂.occurs
  exact toLex.injective (le_antisymm (a₁.least e (he.trans same.symm) hf)
    (a₂.least d (hd.trans same) hc))

theorem Pattern.minimum (h : Pattern c G z a p) (q : Source t G z) (v : V) :
    ∃ k, Minimum G p a v k := by
  let W := Finset.univ.filter (fun d : Dart V => p d.1 = p v ∧ G.crosses p d)
  obtain ⟨d,hp,_,hc⟩ := h.has_cut q v
  have ne : W.Nonempty := ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hc⟩⟩
  obtain ⟨e,he,least⟩ := Finset.exists_min_image W (toLex ∘ shortDart a) ne
  obtain ⟨_,he,hf⟩ := Finset.mem_filter.mp he
  exact ⟨shortDart a e,⟨e,he,hf,rfl⟩,fun i hi hj =>
    least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩)⟩

structure Selected (c : Code B) (G : Map V) (z : V → B.Record)
    (a : RankSep.Record s V) (p : V → Full s) (f : V → Alphabet B) : Prop
    extends Pattern c G z a p where
  tile : ∀ v, (f v).tile = (z v).2
  note : ∀ v, (f v).note = a.posts v
  file : ∀ v, (f v).file =
    fun j => PublicLabels.number (cap s) (a.sets v) (RingHost.near s (places z v) j)
  first : ∀ v, Minimum G p a v (f v).anchor

theorem Pattern.select (h : Pattern c G z a p) (q : Source t G z) :
    ∃ f, Selected c G z a p f := by
  choose k hk using h.minimum q
  let f (v : V) : Alphabet B := ((z v).2,a.posts v,
    (fun j => PublicLabels.number (cap s) (a.sets v) (RingHost.near s (places z v) j)), k v)
  exact ⟨f,h,fun _ => rfl,fun _ => rfl,fun _ => rfl,hk⟩

namespace Selected
variable (h : Selected c G z a p f)
include h

theorem unique {g : V → Alphabet B} (h' : Selected c G z a p g) : f = g :=
  funext fun v => Prod.ext ((h.tile v).trans (h'.tile v).symm)
    (Prod.ext ((h.note v).trans (h'.note v).symm)
      (Prod.ext ((h.file v).trans (h'.file v).symm)
      ((h.first v).agree (h'.first v) rfl)))

theorem same_anchor (hp : p w = p v) : (f w).anchor = (f v).anchor :=
  (h.first w).agree (h.first v) hp

theorem names (q : Source t G z) (v w) (hp : p v = p w)
    (he : (f v).name = (f w).name) : v = w := by
  have hi : (a.posts v).1.1 = (a.posts w).1.1 :=
    (congrArg (fun u : Stencil s => u.1.1) (h.note v)).symm.trans
      (he.trans (congrArg (fun u : Stencil s => u.1.1) (h.note w)))
  apply q.injective c
  rw [← h.checked.vertex v,← h.checked.vertex w]
  change a.names v _ = a.names w _
  rw [h.checked.names_eq (h.toPattern.same.mpr hp),hi]

theorem crosses (v : V) (i : Port) :
    (f v).crosses i ↔ p (G.flip (v,i)).1 ≠ p v := by
  rw [Alphabet.crosses,h.note]
  constructor
  · rintro ⟨b,hb⟩ eq
    rw [h.toPattern.inside v i eq] at hb
    contradiction
  · intro hn
    obtain ⟨b,hb,_⟩ := h.toPattern.outside v i hn
    exact ⟨b,hb⟩

end Selected

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! Keep the original vertex set while certifying all its parts.
Each vertex occurs in exactly one fibre. Empty fibres contribute the
empty assignment and do not need a distinguished vertex. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open JoinPanel
variable {s : Scale} {B : RingHost.Bus s} {V : Type} [Finite V] (c : Code B)
local notation "U" => privateTable c

abbrev GroupInput (H : Map V) (f : V → Alphabet B) :=
  Witness.Input s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c) H f

theorem part_lift (H : Map V) (f : V → Alphabet B) (h : Nonempty V → GroupInput c H f) :
    ∃! r : V → (U).R,
      (∀ v, pull c (r v) = f v) ∧ (Nonempty V → GroupPart c r H) := by
  by_cases ne : Nonempty V
  · obtain ⟨r,hr,hu⟩ := Witness.lift s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
      (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
      H f (h ne)
    refine ⟨r,⟨hr.1,fun _ => ?_⟩,?_⟩
    · unfold GroupPart
      rw [show pull c ∘ r = f from funext hr.1]
      exact ⟨h ne,hr⟩
    · rintro q ⟨eq,hq⟩
      have hq' := hq ne
      unfold GroupPart at hq'
      rw [show pull c ∘ q = f from funext eq] at hq'
      exact hu q hq'.2
  · exact ⟨fun v => (ne ⟨v⟩).elim,⟨fun v => (ne ⟨v⟩).elim,fun n => (ne n).elim⟩,
      fun _ _ => funext fun v => (ne ⟨v⟩).elim⟩

theorem groups_lift (p : V → Full s) (H : Map V) (f : V → Alphabet B)
    (same : ∀ d, p (H.flip d).1 = p d.1)
    (ok : ∀ κ, Nonempty {v // p v = κ} →
      GroupInput c (H.induce (p · = κ)) (f ∘ Subtype.val)) :
    ∃! r : V → (U).R, (∀ v, pull c (r v) = f v) ∧ GroupMaps c p r H := by
  have each (κ) := part_lift c (H.induce (p · = κ)) (f ∘ Subtype.val) (ok κ)
  choose R hR using fun κ => (each κ).exists
  let r : V → (U).R := fun v => R (p v) ⟨v,rfl⟩
  have eq (κ) : (r ∘ Subtype.val : {v // p v = κ} → _) = R κ := by
    funext v
    obtain ⟨v,rfl⟩ := v
    rfl
  refine ⟨r,⟨fun v => (hR _).1 ⟨v,rfl⟩,same,?_⟩,?_⟩
  · intro κ ne
    rw [eq]
    exact (hR κ).2 ne
  · rintro q ⟨hq,hg⟩
    have agree (κ) : (q ∘ Subtype.val : {v // p v = κ} → _) = R κ :=
      (each κ).unique ⟨fun v => hq v.val,hg.part κ⟩ (hR κ)
    exact funext fun v => congrFun (agree (p v)) ⟨v,rfl⟩

theorem GroupMaps.checked {c : Code B} {p : V → Full s} {r : V → (privateTable c).R}
    {H : Map V} (h : GroupMaps c p r H) (κ : Full s) :
    GroupChecked c (fun v : {v // p v = κ} => r v.val) := by
  by_cases ne : Nonempty {v // p v = κ}
  · obtain ⟨hi,hr⟩ := h.part κ ne
    exact Witness.checked s.mesoSize Alphabet.dir Alphabet.root (Alphabet.Test c)
      (B.kit.wt ∘ Alphabet.tile) (B.kit.charge ∘ Alphabet.tile) (fun a => B.kit.cheap a.tile)
      _ _ hi _ hr
  · refine Or.inr ⟨fun v => (ne ⟨v⟩).elim,fun v => (ne ⟨v⟩).elim,fun v => (ne ⟨v⟩).elim,
      bal_tab.mpr ⟨H.induce (p · = κ),fun d => (ne ⟨d.1⟩).elim⟩,?_⟩
    rw [Multiset.map_tab,Multiset.count_tab,Finite.card_le_one_iff_subsingleton]
    exact ⟨fun a _ => (ne ⟨a.val⟩).elim⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The old internal wiring is checked in the common dictionary of each
part. Every crossing slot becomes a stub of the new map, including
the chosen root slot. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
open scoped Classical
local instance localJoinLocal13 {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
  {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
  {a : RankSep.Record s V} {p : V → Full s} {v w : V} {f : V → Alphabet B}

theorem Source.physical (q : Source t G z) (d : Dart V) :
    Physical (B:=B) (places z d.1) ((z d.1).2,d.2) (places z (G.flip d).1)
      ((z (G.flip d).1).2,(G.flip d).2) := by
  rcases (q.woven d.1).2 d.2 with ⟨h,e⟩|⟨i,h,e,_⟩
  · exact .inl ⟨h,congrArg Prod.fst e⟩
  · exact .inr ⟨i,h,e⟩

namespace Selected
variable (h : Selected c G z a p f) (q : Source t G z)
include h

theorem rank (v : V) : (f v).rank = PublicLabels.number (cap s) (a.sets v) (places z v) := by
  rw [Alphabet.rank,Alphabet.name,Alphabet.current,h.note]
  exact h.toPattern.rank v

theorem name (v : V) : (f v).name = (a.posts v).1.1 := by
  rw [Alphabet.name,Alphabet.current,h.note]

theorem anchor_cut (v : V) :
    ∃ w, p w = p v ∧ G.crosses p (w,(f v).dir) ∧ (f w).name = (f v).anchor.1 := by
  obtain ⟨⟨w,i⟩,eq,hc,he⟩ := (h.first v).occurs
  have hi : i = (f v).dir := congrArg Prod.snd he
  exact ⟨w,eq,hi ▸ hc,(h.name w).trans (congrArg Prod.fst he)⟩

include q

theorem fixed (v : V) (e : (f v).name = (f v).anchor.1) :
    G.crosses p (v,(f v).dir) := by
  obtain ⟨w,hw,hc,he⟩ := h.anchor_cut v
  exact (h.names q w v hw (he.trans e.symm)) ▸ hc

theorem inside_edge (d : Dart V) (eq : p (G.flip d).1 = p d.1) :
    (f d.1).Linked d.2 (f (G.flip d).1) (G.flip d).2 := by
  have hs := h.toPattern.sets_eq eq
  refine (short_link _ _ _ (a.fits d.1) (h.toPattern.mem _)
    (by rw [←hs]; exact h.toPattern.mem _) (h.toPattern.neighbor _)
    (h.rank _)
    (by rw [←hs]; exact h.rank _) (h.file _) (by rw [←hs]; exact h.file _)).mpr ?_
  rw [h.tile,h.tile]
  exact q.physical d

theorem near (v : V) (i : Port) :
    let d := (G.cut p).flip (v,i)
    (f v).Near i (f d.1) d.2 := by
  dsimp only
  have hp := G.cut_key p (v,i)
  refine ⟨(h.same_anchor hp).symm,?_,?_⟩
  · rw [Alphabet.key,Alphabet.key,Alphabet.current,Alphabet.current,h.note,h.note]
    exact (h.toPattern.same_key hp).symm
  by_cases cut : G.crosses p (v,i)
  · obtain ⟨b,hb,_⟩ := h.toPattern.outside v i (Ne.symm cut)
    rw [h.note,hb,G.cut_fixed p _ cut]
    refine ⟨rfl,?_⟩
    unfold Alphabet.First
    rw [← Prod.Lex.toLex_le_toLex (x := (f v).anchor) (y := ((f v).name,i)),h.name]
    exact (h.first v).least (v,i) rfl cut
  · have eq : p (G.flip (v,i)).1 = p v := (not_not.mp cut).symm
    rw [h.note,h.toPattern.inside v i eq,G.cut_flip p,ite_eq_right cut]
    exact ⟨Prod.ext (congrArg Prod.fst (h.note _)).symm rfl,h.inside_edge q _ eq⟩

theorem test (v) : Alphabet.Test c ((G.cut p).env f v) := by
  refine ⟨?_,?_,fun e => (h.crosses v _).mpr (Ne.symm (h.fixed q v e)),fun i => h.near q v i⟩
  · change (f v).name = finProdFinEquiv ((f v).rank,c (f v).tile)
    rw [h.name,h.rank,h.tile,h.toPattern.digits]
  · change RankSep.accepts (f v).note
    rw [h.note]
    exact h.checked.localOK v

end Selected
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
