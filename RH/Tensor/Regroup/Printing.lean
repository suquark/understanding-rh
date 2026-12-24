module
public import RH.Tensor.Regroup.Root
public import RH.Tensor.Regroup.Collect
public import RH.Tensor.Regroup.Labels

/-! A displayed vertex emits its own history. It also emits the history
on the far side of a cut. Every unused port repeats its own track and
tile. An unmarked vertex contributes neither an input bit nor a pin. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Separator
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
  {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
  {a : RankSep.Record s V} {p : V → Full s} {v w : V} {r : V → (privateTable c).R}

def report (c : Code B) (G : Map V) (z : V → B.Record) (a : RankSep.Record s V)
    (p : V → Full s) (r : V → (privateTable c).R) (v : V) : Display B :=
  (read c (r v),⟨(a.sets v).card,Nat.lt_succ_of_le (a.fits v)⟩,pathAt c z a v,
    fun i => if p (G.flip (v,i)).1 = p v then pathAt c z a v
      else pathAt c z a (G.flip (v,i)).1,
    fun i => if p (G.flip (v,i)).1 = p v then ((z v).2,i)
      else ((z (G.flip (v,i)).1).2,(G.flip (v,i)).2),
    if B.marked (z v).2 then (z v).1.2 else (false,0,false))

def publish (c : Code B) (G : Map V) (z : V → B.Record) (a : RankSep.Record s V)
    (p : V → Full s) (r : V → (privateTable c).R) (v : V) : Option (Display B) :=
  if tag c (r v) = 0 then none else some (report c G z a p r v)

local notation "A" => report c G z a p r
local notation "M" => publish c G z a p r

omit [Fintype V] in
theorem published {u : Display B} (e : M v = some u) :
    A v = u ∧ tag c (r v) ≠ 0 := by
  unfold publish at e
  split at e
  · contradiction
  · exact ⟨Option.some.inj e,by assumption⟩

omit [Fintype V] in
theorem posted {u : Display B} (e : M v = some u) :
    u.bad ∨ u.row.visible := by
  obtain ⟨rfl,hn⟩ := published e
  change JoinPanel.Split.bad (read c (r v)) ∨ (read c (r v)).row.visible
  unfold tag at hn
  cases hr : read c (r v) with
  | inl y =>
    refine Or.inr ?_
    by_contra no
    rw [hr] at hn
    exact hn (ite_eq_right no)
  | inr y => exact Or.inl rfl

namespace Selected
variable (h : Selected c G z a p (pull c ∘ r)) (q : Source t G z)
include h

theorem display_note (v) (u) (e : M v = some u) : u.row.note = a.posts v := by
  obtain ⟨rfl,_⟩ := published e
  exact h.note v

theorem displays : Displays c p r (allRows M) M := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro v u e
    obtain ⟨rfl,hn⟩ := published e
    change (read c (r v)).display = {some (read c (r v))}
    unfold tag at hn
    cases hr : read c (r v) with
    | inr b => rfl
    | inl y =>
      by_cases hy : y.visible
      · exact ite_eq_left hy
      · rw [hr] at hn
        exact (hn (ite_eq_right hy)).elim
  · intro v e
    by_contra no
    simp [publish,no] at e
  · intro v u e
    refine h.toPattern.partOfDisplay (h.display_note v u e) ?_
    obtain ⟨rfl,_⟩ := published e
    rfl

theorem cross_report (d : Dart V) (hd : G.crosses p d) : ∃ u, M d.1 = some u :=
  h.displays.vis d.1 (.inr (.inr ⟨d.2,(h.crosses d.1 d.2).mpr (Ne.symm hd)⟩))

theorem emitted (u : Display B) (e : M v = some u) (i : Port) :
    u.row.crosses i ↔ p (G.flip (v,i)).1 ≠ p v := by
  rw [h.displays.row v u e]
  exact h.crosses v i

omit [Fintype V] h in
theorem site (v : V) : (A v).site = places z v :=
  pathAt_zero c z a v

theorem stamp_marked (v : V) (hm : B.marked (z v).2) : (A v).record = z v := by
  have he : ((A v).bit,(A v).pin) = (z v).1.2 :=
    by simp only [Display.bit,Display.pin,report,ite_eq_left hm]
  exact Prod.ext (Prod.ext (pathAt_zero c z a v) he) (h.tile v)

include q in
theorem ranks : PublicLabels.Honest (RingHost.near s) ((allRows M).bind Display.requests) := by
  apply h.toPattern.ranksOfDisplay q h.display_note _ _ h.cross_report
  all_goals
    intro v u e
    obtain ⟨rfl,_⟩ := published e
    first | rfl | exact fun _ => rfl | exact h.file v

end Selected
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end

/-! The token on a cut dart is independent of which of the two
ordered dictionaries was used. In particular the load is preserved
exactly. The two endpoint reports therefore cancel position by
position in the original map. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Selected
open Separator
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {V : Type} [Fintype V]
    {t : B.Deal x} {G : Map V} {z : V → B.Record} {c : Code B}
    {a : RankSep.Record s V} {p : V → Full s} {r : V → (privateTable c).R}
    (h : Selected c G z a p (pull c ∘ r)) (q : Source t G z)

local notation "A" => report c G z a p r
local notation "M" => publish c G z a p r

include h

theorem header (v : V) :
    (A v).selfPath = RankSep.history (rate s) (a.posts v).1 := by
  change RankSep.history _ (pull c (r v)).current = _
  rw [Alphabet.current,show (pull c (r v)).note = _ from h.note v]

theorem incoming (v : V) (i : Port) (hc : G.crosses p (v,i)) :
    Follows c z a v (G.flip (v,i)).1 ((A v).row.incoming i) := by
  obtain ⟨b,hb,hf⟩ := h.toPattern.outside v i (Ne.symm hc)
  change Follows _ _ _ _ _ ((pull c (r v)).incoming i)
  rw [Alphabet.incoming,show (pull c (r v)).note = _ from h.note v,hb]
  exact hf

theorem matched (v : V) (i : Port) (hc : G.crosses p (v,i)) :
    (A v).there i = (A (G.flip (v,i)).1).here (G.flip (v,i)).2 := by
  rw [Display.there,Display.here,Display.ownName,h.header]
  refine Prod.ext ?_ ?_
  · change (if p (G.flip (v,i)).1 = p v then ((z v).2,i)
      else ((z (G.flip (v,i)).1).2,(G.flip (v,i)).2)) =
        ((pull c (r (G.flip (v,i)).1)).tile,(G.flip (v,i)).2)
    exact (ite_eq_right (Ne.symm hc)).trans (Prod.ext (h.tile _).symm rfl)
  · have he : (A v).other i = pathAt c z a (G.flip (v,i)).1 := ite_eq_right (Ne.symm hc)
    rw [he]
    exact (h.incoming v i hc).pair (h.toPattern.own _)

theorem used (v : V) (i : Port) (hc : (A v).row.crosses i) : G.crosses p (v,i) :=
  Ne.symm ((h.crosses v i).mp hc)

include q

theorem printed (v) (u : Display B) (e : M v = some u) : u.Printed := by
  have ok := posted e
  obtain ⟨rfl,_⟩ := published e
  refine ⟨ok,?_,?_,?_⟩
  · intro hm
    have no : B.marked (z v).2 ≠ true := by rw [← h.tile v]; exact hm
    simp only [Display.bit,Display.pin,report,ite_eq_right no, and_self]
  · intro i no
    have eq : p (G.flip (v,i)).1 = p v := not_not.mp ((h.crosses v i).not.mp no)
    refine ⟨ite_eq_left eq,?_⟩
    change (if p (G.flip (v,i)).1 = p v then ((z v).2,i)
      else ((z (G.flip (v,i)).1).2,(G.flip (v,i)).2)) = _
    exact (ite_eq_left eq).trans (Prod.ext (h.tile v).symm rfl)
  · intro i hc
    have cross := h.used v i hc
    have diff : p (G.flip (v,i)).1 ≠ p v := Ne.symm cross
    constructor
    · have right : (A v).peer i = ((z (G.flip (v,i)).1).2,(G.flip (v,i)).2) :=
        ite_eq_right diff
      have track : (A v).other i = pathAt c z a (G.flip (v,i)).1 :=
        ite_eq_right diff
      have left : (A v).row.tile = (z v).2 := h.tile v
      rw [right,track,left,pathAt_zero,site]
      exact q.physical (v,i)
    · rw [h.matched v i cross]
      change (A (G.flip (v,i)).1).part ≠ (A v).part
      have owner (k) : (A k).part = p k := h.toPattern.partOfDisplay (h.note k) rfl
      rw [owner,owner]
      exact diff

theorem balance :
    InBal ((allRows M).bind (fun u => Multiset.tab (fun i => (u.here i,u.there i)))) := by
  refine JoinMap.balance_of_real (pull c ∘ r) M h.displays.row h.displays.vis
    (h.printed q) G p ?_ ?_
  · funext d
    exact propext (ne_comm.trans (h.crosses d.1 d.2).symm)
  · rintro ⟨v,i⟩ hc u hu w hw
    obtain ⟨rfl,_⟩ := published hu
    obtain ⟨rfl,_⟩ := published hw
    exact h.matched v i hc

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Selected
end
end
