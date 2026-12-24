import RH.Tensor.Regroup.Register

/-! Tests for the station dictionary in the actual public register. No
projection below assumes that two valid proposals use the same input. -/
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.RegisterCheck
open Params PublicRows
open scoped Classical
set_option exponentiation.threshold 6000
set_option synthInstance.maxSize 2048
variable {s : Scale} {B : RingHost.Bus s} {x y : s.Input} {q r : Multiset (Row B)}

theorem same_rows (a : (soup B).Valid x q) (b : (soup B).Valid y r) :
    shown q = shown r ↔ q = r := by
  refine ⟨fun h => ?_,fun h => congrArg shown h⟩
  let u : (register B).Proposal := ⟨q,x,a⟩
  let v : (register B).Proposal := ⟨r,y,b⟩
  have w : unwrap B u = unwrap B v := Subtype.ext h
  exact congrArg Subtype.val ((once B).injective w)

theorem no_empty_display (a : (soup B).Valid x q) : shown q ≠ 0 := by
  have h := PublicHead.inputs_card (valid_iff.mp a).1.heads
  intro empty
  rw [empty,Multiset.filterMap_zero,Multiset.card_zero] at h
  exact (Nat.mul_pos s.N_pos s.L_pos).ne h

theorem no_new_key (a : (soup B).Valid x q) (u : Grant s) (hu : u ∈ aux q) :
    ∃ v ∈ shown q, v.key = (PublicLabels.rowKey u,none) := by
  let e : (register B).Proposal := ⟨q,x,a⟩
  apply Multiset.mem_map.mp
  apply (support B e _).mp
  change _ ∈ q.map key
  have mem : Sum.inr u ∈ pack (shown q) (aux q) :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨u,hu,rfl⟩))
  rw [recover] at mem
  exact Multiset.mem_map.mpr ⟨_,mem,rfl⟩

private theorem tracks {I : Type} [Finite I]
    (g : I → PublicLabels.Claim (Full s) (RingHost.Site s) (cap s)) :
    (Multiset.tab (fun i => Sum.inl (g i) : I → Ask s)).filterMap PublicLabels.active = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro v hv
  obtain ⟨x,hx,eq⟩ := (Multiset.mem_filterMap ..).mp hv
  obtain ⟨i,rfl⟩ := Multiset.mem_tab.mp hx
  cases eq

private theorem table_count (m : Multiset (Display B)) :
    (PublicLabels.requests (m.bind Display.requests)).card = m.card := by
  unfold PublicLabels.requests
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.cons_bind,Multiset.filterMap_add,Multiset.card_add,ih,Multiset.card_cons,
      Display.requests,Multiset.filterMap_add,Multiset.filterMap_add,tracks,tracks]
    rw [add_zero,add_zero,Nat.add_comm _ m.card]
    rfl

/-- Each display contributes one centre, three neighbours and the
five histories. No station requests neighbours along a history. -/
theorem before_dedup (m : Multiset (Display B)) :
    (PublicLabels.raised (RingHost.near s) (m.bind Display.requests)).card =
      m.card * (4 + 5 * (count s + 1)) := by
  rw [PublicLabels.raised_card,table_count]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.cons_bind,Multiset.card_add,Display.requests_card,
      Multiset.card_cons,Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    omega

noncomputable section
local instance {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

private theorem same_size {A : Type} {a b : DecidableEq A} {m : Multiset A} :
    (@Multiset.dedup A a m).card = (@Multiset.dedup A b m).card := by
  rw [Subsingleton.elim a b]

/-- Repeated claims from paths or from the three directions contribute
one grant per distinct claim. Displayed records retain multiplicity. -/
theorem exact_size (a : (soup B).Valid x q) :
    q.card = (shown q).card +
      (PublicLabels.raised (RingHost.near s) ((shown q).bind Display.requests)).dedup.card := by
  have paid := (PublicLabels.paid_iff_bill (RingHost.near s)).mpr (valid_iff.mp a).2
  have len := length_pack (shown q) (aux q)
  rw [recover] at len
  have g := congrArg Multiset.card paid.granted
  rw [Multiset.card_map] at g
  exact len.trans (congrArg ((shown q).card + ·) (g.trans same_size))

end

#print axioms PublicRows.complete
#print axioms PublicRows.once
#print axioms PublicRows.keys
#print axioms PublicRows.shift_eq
#print axioms PublicRows.display_eq
#print axioms PublicRows.one
#print axioms PublicRows.short
#print axioms same_rows
#print axioms no_empty_display
#print axioms no_new_key
#print axioms exact_size
#print axioms before_dedup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.RegisterCheck
