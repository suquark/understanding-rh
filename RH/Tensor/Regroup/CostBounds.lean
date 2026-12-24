module
public import RH.Tensor.Regroup.Public
import RH.Tactics.Diagonal
public import RH.Tensor.Regroup.Headers

/-! A key with rows must have a root. The root posts one unit
against a threshold of one and supplies capacity for all the rows.
The cap is needed only to prove the reverse implication. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.PublicRows
open scoped Classical
variable {R K : Type}

def load (n : ℕ) (b : Bool) : ℤ := if b then 1-(n:ℤ) else 1

def ticket (key : R → K) (root : R → Bool) (n : ℕ) (r : R) : K ⊕ K → ℤ :=
  Sum.elim (postAt (key r) (root r).toNat) (postAt (key r) (load n (root r)))

def limit : K ⊕ K → Bool := Sum.elim (fun _ => true) (fun _ => false)

def roots (key : R → K) (root : R → Bool) (m : Multiset R) (k : K) :=
  ((Jobs.fiber key m k).filter (fun r => root r = true)).card

variable (key : R → K) (root : R → Bool) (n : ℕ) (m : Multiset R) (k : K)

theorem ticket_sum :
    (m.map (ticket key root n)).sum (.inl k) = (roots key root m k:ℤ) ∧
    (m.map (ticket key root n)).sum (.inr k) =
      ((Jobs.fiber key m k).card:ℤ) - n * (roots key root m k:ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp [roots]
  | cons r m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Pi.add_apply,ih.1,ih.2]
    by_cases h : key r = k
    · cases u : root r <;> simp [roots,Jobs.fiber,ticket,postAt,load,u,h] <;>
        first | apply And.intro <;> ring | ring
    · simp [roots,Jobs.fiber,ticket,postAt,load,h,Ne.symm h]

theorem ticket_iff (h : m.card ≤ n) :
    (∀ d, (m.map (ticket key root n)).sum d ≤ ((limit d).toNat:ℤ)) ↔
      ∀ k ∈ m.map key, roots key root m k = 1 := by
  rw [Sum.forall]
  constructor
  · rintro ⟨a,b⟩ k hk
    specialize a k
    specialize b k
    rw [(ticket_sum key root n m k).1] at a
    rw [(ticket_sum key root n m k).2] at b
    simp only [limit,Sum.elim_inl,Sum.elim_inr,Bool.toNat_true,Bool.toNat_false,
      Nat.cast_one,Nat.cast_zero] at a b
    obtain ⟨r,hr,eq⟩ := Multiset.mem_map.mp hk
    have pos : 0 < (Jobs.fiber key m k).card :=
      Multiset.card_pos.mpr (by
        intro empty
        have mem : r ∈ Jobs.fiber key m k := (Jobs.mem_fiber _).mpr ⟨hr,eq⟩
        simp [empty] at mem)
    have ne : roots key root m k ≠ 0 := by
      intro hz
      rw [hz,Nat.cast_zero,mul_zero] at b
      omega
    omega
  · intro one
    have miss (k : K) (hk : k ∉ m.map key) : Jobs.fiber key m k = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
      exact hk (Multiset.mem_map.mpr ⟨r,(Jobs.mem_fiber _).mp hr⟩)
    constructor
    · intro k
      rw [(ticket_sum key root n m k).1]
      by_cases hk : k ∈ m.map key
      · simp [one k hk,limit]
      · simp [roots,miss k hk,limit]
    · intro k
      rw [(ticket_sum key root n m k).2]
      by_cases hk : k ∈ m.map key
      · have c : (Jobs.fiber key m k).card ≤ n :=
          (Multiset.card_le_card (Multiset.filter_le ..)).trans h
        simpa [one k hk,limit,sub_nonpos] using
          (show ((Jobs.fiber key m k).card:ℤ) - n * (roots key root m k:ℤ) ≤ 0 by
            rw [one k hk]; omega)
      · simp [roots,miss k hk,limit]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.PublicRows
end
end

/-! Count the actual multiset, allowing repeated rows and unused keys.
A proposal is included as soon as one input accepts its public rows.
No test on the numerical panels is needed for this estimate. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Params
open scoped Classical
set_option exponentiation.threshold 5000
variable {s : Scale} (A : Register s)

theorem cap_of_size (h : A.data.cap ≤ terminals posts s * fuel s) :
    A.data.cap + terminals last s ≤ s.N * s.B (peak - gap/10) := by
  exact (Nat.add_le_add_right h _).trans (by diag_bound s)

theorem exterior_of_format (f : A.Format) (h : A.data.cap ≤ terminals posts s * fuel s) :
    Fintype.card A.Proposal ≤ 2^terminals last s := by
  have card : Nat.card A.data.Row ≤ 2^fuel s := by
    have hr := Nat.card_le_card_of_injective _ f.base.row.encNat.injective
    rw [Nat.card_fin] at hr
    exact hr.trans (Nat.pow_le_pow_right (by decide) f.base.row_fast.len_le)
  rw [← Nat.card_eq_fintype_card]
  refine (Multiset.card_of_cardBound A.data.cap (fun _ ok => ok.choose_spec.size)).trans ?_
  diag_bound s [card,h]

theorem sum_atKey (e : A.Proposal) :
    (∑ k : A.Keys e, A.atKey e.val k.val) = e.val := by
  let f (k : A.Keys e) := A.atKey e.val k.val
  have hk (k : A.Keys e) (r) (hr : r ∈ f k) : A.data.key r = k.val :=
    ((Jobs.mem_fiber _).mp hr).2
  apply Jobs.fiber_injective A.data.key
  funext k
  by_cases h : k ∈ e.val.map A.data.key
  · exact Jobs.fiber_sum_hit A.data.key f Subtype.val hk Subtype.val_injective ⟨k,h⟩
  · rw [Jobs.fiber_sum_miss A.data.key f Subtype.val hk k
        (fun j eq => h (eq ▸ j.property))]
    symm
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    obtain ⟨hr,hk'⟩ := (Jobs.mem_fiber _).mp hr
    exact h (Multiset.mem_map.mpr ⟨r,hr,hk'⟩)

theorem sum_display (e : A.Proposal) :
    (∑ k : A.Keys e, (A.display e.val k.val).card) = (e.val.filterMap A.tag).card := by
  let emit : Multiset A.data.Row →+ Multiset A.Y :=
    { toFun := Multiset.filterMap A.tag
      map_zero' := by simp
      map_add' := by intros; simp }
  have h := congrArg Multiset.card ((map_sum emit _ _).symm.trans (congrArg emit (A.sum_atKey e)))
  simpa only [Multiset.card_sum] using! h

theorem keys_eq_roots (e : A.Proposal)
    (roots : ∀ k : A.Keys e, ((A.atKey e.val k.val).filter (fun r => A.root r = true)).card = 1) :
    Fintype.card (A.Keys e) = (e.val.filter (fun r => A.root r = true)).card := by
  let keep : Multiset A.data.Row →+ Multiset A.data.Row :=
    { toFun := Multiset.filter (fun r => A.root r = true)
      map_zero' := by simp
      map_add' := by intros; simp }
  have h := congrArg Multiset.card ((map_sum keep _ _).symm.trans (congrArg keep (A.sum_atKey e)))
  rw [Multiset.card_sum] at h
  change (∑ k : A.Keys e, ((A.atKey e.val k.val).filter (fun r => A.root r = true)).card) =
    (e.val.filter (fun r => A.root r = true)).card at h
  simpa only [roots, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using h

theorem count_of_displays (e : A.Proposal)
    (roots : ∀ k : A.Keys e, ((A.atKey e.val k.val).filter (fun r => A.root r = true)).card = 1)
    (shown : ∀ r, A.root r = true → A.tag r ≠ none)
    (short : (e.val.filterMap A.tag).card ≤ terminals posts s) :
    Fintype.card (A.Keys e) ≤ terminals posts s := by
  have h (m : Multiset A.data.Row) :
      (m.filter (fun r => A.root r = true)).card ≤ (m.filterMap A.tag).card := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      cases hr : A.root r <;> cases ht : A.tag r <;> simp [hr,ht] <;> first
        | exact (shown r hr ht).elim
        | omega
  exact (A.keys_eq_roots e roots).trans_le ((h e.val).trans short)

theorem valid_of_format (f : A.Format)
    (labels : Fintype.card A.Y ≤ 2^s.B 200) (unit : ∀ r, A.data.weight r = 1)
    (complete : ∀ x m, (∀ d, A.data.charges m d + ∑ p, A.data.extCharge p (x p) d ≤
      (A.data.threshold d).toNat) → A.data.Valid x m)
    (size : A.data.cap ≤ terminals posts s * fuel s)
    (shown : ∀ r, A.root r = true → A.tag r ≠ none)
    (roots : ∀ e : A.Proposal, ∀ k : A.Keys e,
      ((A.atKey e.val k.val).filter (fun r => A.root r = true)).card = 1)
    (short : ∀ e : A.Proposal, (e.val.filterMap A.tag).card ≤ terminals posts s) :
    A.Valid := by
  refine ⟨labels, unit, complete, A.cap_of_size size, A.exterior_of_format f size,
    roots, fun e => A.count_of_displays e (roots e) shown (short e), fun e => ?_⟩
  rw [A.sum_display]
  exact short e

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! The header at the origin supplies N*L copies of its pin. Each site
requests one copy, including the origin. The third family of charges
matches the bit requests to the bits of the announced headers. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical

abbrev Col (s : Scale) := (RingHost.Site s × Bool) ⊕ s.Pin ⊕ Need s
abbrev Coord (s : Scale) := Col s ⊕ Col s
variable {s : Scale}

def both (v : Col s → ℤ) : Coord s → ℤ := Sum.elim v (-v)

def announce (h : RingHost.Header s) : Col s → ℤ :=
  Sum.elim (postAt (label h) 1)
    (Sum.elim (postAt (pin h) (if atOrigin h then 1 - ((s.N*s.L:ℕ):ℤ) else 1))
      (∑ j : Fin (RingHost.headerLen s), postAt (bit h j) 1))

def demand (a : Need s) : Col s → ℤ := Sum.elim 0 (Sum.elim 0 (postAt a (-1)))

/-- The exterior input has one bit per address. At that address we
post the required bit at the first station and zero at every other slot. -/
def atSlot (j : Fin s.L) (a : s.pid × Bool) : RingHost.Site s × Bool :=
  ((a.1,j),if j = RingHost.first s then a.2 else false)

def external (p : s.pid) (b : Bool) : Col s → ℤ :=
  Sum.elim (∑ j, postAt (atSlot j (p,b)) (-1)) 0

def Pay (x : s.Input) (H : Multiset (RingHost.Header s)) (R : Multiset (Need s)) : Prop :=
  ∀ d, (H.map (both ∘ announce)).sum d + (R.map (both ∘ demand)).sum d +
      (∑ p, both (external p (x p)) d) ≤ 0

private theorem sum_post {D : Type} [DecidableEq D] (m : Multiset D) (d : D) (z : ℤ) :
    (m.map (fun a => postAt a z)).sum d = m.count d * z := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,ih,Multiset.count_cons]
    simp only [postAt_apply,Nat.cast_add,add_mul]
    split <;> simp
    omega

private theorem tab_post {D I : Type} [Fintype I] [DecidableEq D] (f : I → D) (d : D) (z : ℤ) :
    (∑ i, postAt (f i) z d) = (Multiset.tab f).count d * z := by
  simpa only [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply] using sum_post (Multiset.tab f) d z

theorem sum_announce (H : Multiset (RingHost.Header s)) :
    (H.map announce).sum = Sum.elim
      (fun a => ((H.map label).count a : ℤ))
      (Sum.elim (fun i => ((H.map pin).count i : ℤ) -
          ((s.N*s.L) • ((H.filter atOrigin).map pin)).count i)
        (fun b => ((H.bind bits).count b : ℤ))) := by
  induction H using Multiset.induction_on with
  | empty => funext d; rcases d with _|_|_ <;> simp
  | cons h H ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    funext d
    rcases d with a|i|b
    · simp [announce,postAt_apply,Multiset.count_cons]; split <;> omega
    · simp only [announce,Pi.add_apply,Sum.elim_inr,Sum.elim_inl]
      generalize s.N*s.L = N
      by_cases he : atOrigin h <;>
        simp [he,postAt_apply,Multiset.count_cons,Multiset.count_nsmul,mul_add]
        <;> split <;> ring
    · simp only [announce, Pi.add_apply, Sum.elim_inr, Finset.sum_apply,
        Multiset.cons_bind, Multiset.count_add, Nat.cast_add]
      rw [tab_post (bit h), mul_one]; rfl

theorem sum_demand (R : Multiset (Need s)) :
    (R.map demand).sum = Sum.elim (0 : RingHost.Site s × Bool → ℤ) (Sum.elim (0 : s.Pin → ℤ)
      (fun a => -(R.count a : ℤ))) := by
  induction R using Multiset.induction_on with
  | empty => funext d; rcases d with _|_|_ <;> simp
  | cons a R ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    funext d
    rcases d with d|d|d <;> simp [demand,postAt_apply, Multiset.count_cons]
    split <;> omega

private theorem paid_eq (x : s.Input) (H : Multiset (RingHost.Header s)) (R : Multiset (Need s)) :
    Pay x H R ↔ ∀ c, (H.map announce).sum c + (R.map demand).sum c +
      (∑ p, external p (x p) c) = 0 := by
  rw [Pay, Sum.forall]
  simp only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def,
    both, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Multiset.sum_map_neg, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨h,k⟩ c
    specialize h c
    specialize k c
    omega
  · intro h
    exact ⟨fun c => (h c).le, fun c => by specialize h c; omega⟩

private theorem external_total (x : s.Input) (a : RingHost.Site s × Bool) :
    (∑ p, external p (x p) (.inl a)) =
      (Multiset.tab (fun v => (v,RingHost.input x v))).count a * (-1 : ℤ) := by
  refine Eq.trans ?_ (tab_post (fun v => (v,RingHost.input x v)) a (-1))
  rw [Fintype.sum_prod_type]
  simp only [external,Sum.elim_inl,Finset.sum_apply]
  rfl

private theorem external_other (x : s.Input) (a : s.Pin ⊕ Need s) :
    (∑ p, external p (x p) (.inr a)) = 0 := by simp [external]

theorem pay_iff (x : s.Input) (H : Multiset (RingHost.Header s)) (R : Multiset (Need s)) :
    Pay x H R ↔ Checked x H R := by
  rw [paid_eq,sum_announce,sum_demand]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr,external_total,external_other,Pi.zero_apply,
    add_zero,mul_neg,mul_one]
  constructor
  · rintro ⟨lab,i,r⟩
    exact ⟨Multiset.ext.mpr fun a => by specialize lab a; omega,
      Multiset.ext.mpr fun a => by specialize i a; omega,
      Multiset.ext.mpr fun a => by specialize r a; omega⟩
  · intro h
    simp [h.inputs,h.common,h.requests]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end

/-! A header supplies a single site label, a pin balance and one request
per encoded bit. An address contributes only its L station labels. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical
open Codec
set_option exponentiation.threshold 6000

abbrev siteLabelCodec (s : Scale) : Codec (RingHost.Site s × Bool) :=
  (RingHost.siteCodec s).prod bool

abbrev needCodec (s : Scale) : Codec (Need s) := (RingHost.siteCodec s).prod ((fin (RingHost.headerLen s)).prod bool)
abbrev colCodec (s : Scale) : Codec (Col s) := (siteLabelCodec s).sum (s.pinCodec.sum (needCodec s))
abbrev codec (s : Scale) : Codec (Coord s) := (colCodec s).sum (colCodec s)

variable {w : ℕ}

theorem fast_need (s : Scale) : (needCodec s).Fast w (s.B (10^10)) := by
  have hlen : Nat.clog 2 (RingHost.headerLen s) ≤ 4*s.L+3 := by
    apply le_trans _ (RingHost.header_len s)
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact Nat.lt_two_pow_self.le
  exact ((RingHost.fast_siteCodec s).prod ((fast_fin _).prod fast_bool)).mono (by diag_bound s [hlen])

theorem fast_codec (s : Scale) : (codec s).Fast w (s.B (10^12)) := by
  have a := (RingHost.fast_siteCodec s).prod (fast_bool (w:=w))
  have f := a.sum (s.fast_pinCodec.sum (fast_need (w:=w) s))
  exact (f.sum f).mono (by diag_bound s)

theorem origin_test (s : Scale) : Test w (RingHost.headerCodec s).src (s.B (10^10)) atOrigin := by
  have a := Easy.id (RingHost.headerCodec s) (w:=w) (k:=0)
  exact (a.fst.eq_const (RingHost.origin s)).mono (by diag_bound s [(RingHost.fast_siteCodec s (w:=w)).len_le])

theorem shift_bound {s : Scale} (h : RingHost.Header s) : (shift h).natAbs ≤ 2^s.B (10^10) := by
  unfold shift
  split
  · rw [RingHost.shift, Int.natAbs_neg, Int.natAbs_natCast]
    exact h.2.2.1.isLt.le.trans (by diag_bound s)
  · exact Nat.zero_le _

theorem shift_easy (s : Scale) : Digits w (RingHost.headerCodec s).src (s.B (10^11)) shift := by
  have a := Easy.id (RingHost.headerCodec s) (w:=w) (k:=0)
  have r := a.snd.snd.fst.fin_val.cast.neg (s.B (10^10)) (fun h => by
    rw [Int.natAbs_natCast]
    exact h.2.2.1.isLt.le.trans (by diag_bound s))
  exact (Digits.ite (origin_test s) r (Digits.const (k:=0) 0)).mono (by diag_bound s)

theorem bit_easy {s : Scale} (j : Fin (RingHost.headerLen s)) :
    (needCodec s).Easy w (RingHost.headerCodec s).src 0 (fun h => bit h j) := by
  have a := Easy.id (RingHost.headerCodec s) (w:=w) (k:=0)
  have b : bool.Easy w (RingHost.headerCodec s).src 0 (fun h => RingHost.headerBit s h j) :=
    easy_bool_iff.mpr (a ((Finite.equivFin _).symm j))
  exact a.fst.prod ((Easy.const (c:=fin _) j).prod b)

theorem announce_fast (s : Scale) :
    (codec s).Emits w (RingHost.headerCodec s).src (s.B (10^12)) (both ∘ announce) := by
  have a := Easy.id (RingHost.headerCodec s) (w:=w) (k:=0)
  have addr : (siteLabelCodec s).Easy w (RingHost.headerCodec s).src 1 label :=
    (a.fst.prod a.snd.fst).mono (Nat.zero_le _)
  have site := Emits.single addr (Digits.const 1) (fun _ => by decide) le_rfl
  have bal : Digits w (RingHost.headerCodec s).src (s.B (10^11))
      (fun h => if atOrigin h then 1 - ((s.N*s.L:ℕ) : ℤ) else 1) :=
    (Digits.ite (origin_test s) (Digits.const (k:=0) _) (Digits.const (k:=0) _)).mono
      (by diag_bound s)
  have pub := Emits.single (a.snd.snd.mono (Nat.zero_le _)) bal (fun h => by
    have hb : s.N*s.L ≤ 2^(s.B (10^11)) := by diag_bound s
    have hp := Nat.mul_pos s.N_pos s.L_pos
    split <;> omega) (s.B_pos _)
  have each (j : Fin (RingHost.headerLen s)) := Emits.single
    ((bit_easy (w:=w) j).mono (show 0 ≤ 1 by decide)) (Digits.const 1) (fun _ => by decide) le_rfl
  have t := site.sumElim (pub.sumElim (Emits.sum each))
  exact (t.sumElim t.neg).mono (by rw [Fintype.card_fin]; diag_bound s [RingHost.header_len s])

theorem demand_fast (s : Scale) :
    (codec s).Emits w (needCodec s).src 13 (both ∘ demand) := by
  have t := Emits.single (Easy.id (w:=w) (k:=1) (needCodec s)) (Digits.const (-1))
    (fun _ => by decide) le_rfl
  have u := (t.inr s.pinCodec).inr (siteLabelCodec s)
  exact u.sumElim u.neg

theorem external_fast (s : Scale) :
    (codec s).Emits w (Soup.inputCodec s).src (s.B (10^12)) (fun p => both (external p.1 p.2)) := by
  have src := Easy.id (w:=w) (k:=1) (Soup.inputCodec s)
  have addr (j : Fin s.L) : (siteLabelCodec s).Easy w (Soup.inputCodec s).src 1 (atSlot j) := by
    have station := src.fst.prod (Easy.const (c:=fin s.L) j)
    by_cases e : j = RingHost.first s
    · rw [show atSlot j = (fun a => ((a.1,j),a.2)) from funext fun a => by simp [atSlot,e]]
      exact station.prod src.snd
    · rw [show atSlot j = (fun a => ((a.1,j),false)) from funext fun a => by simp [atSlot,e]]
      exact station.prod (Easy.const (c:=bool) false)
  have each (j : Fin s.L) := Emits.single (addr j) (Digits.const (-1))
    (fun _ => by decide) le_rfl
  have t := Emits.sum each
  have u := t.inl (s.pinCodec.sum (needCodec s))
  exact (u.sumElim u.neg).mono (by rw [Fintype.card_fin]; diag_bound s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end

/-! One row may announce a header and request its leading bit at once.
Filtering these two projections separately preserves every multiplicity. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical
open Codec
set_option exponentiation.threshold 6000

variable {s : Scale} {σ : Type}

theorem sum_filterMap {α β : Type} [AddCommMonoid β] (m : Multiset σ)
    (f : σ → Option α) (g : α → β) :
    ((m.filterMap f).map g).sum = (m.map fun r => (f r).elim 0 g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m h => cases e : f r <;> simp [e, h]

variable (header : σ → Option (RingHost.Header s)) (request : σ → Option (Need s))

def row (r : σ) : Coord s → ℤ :=
  (header r).elim 0 (both ∘ announce) + (request r).elim 0 (both ∘ demand)

def amount (r : σ) : ℤ := (header r).elim 0 shift

theorem row_iff (x : s.Input) (m : Multiset σ) :
    (∀ d, (m.map (row header request)).sum d + (∑ p, both (external p (x p)) d) ≤ 0) ↔
    Checked x (m.filterMap header) (m.filterMap request) := by
  rw [← pay_iff, Pay, sum_filterMap, sum_filterMap]
  unfold row
  rw [Multiset.sum_map_add]
  rfl

theorem amount_eq (m : Multiset σ) :
    (m.map (amount header)).sum = ((m.filterMap header).map shift).sum :=
  (sum_filterMap m header _).symm

theorem amount_bound (r : σ) : (amount header r).natAbs ≤ 2^s.B (10^10) := by
  unfold amount
  cases header r with
  | none => exact Nat.zero_le _
  | some h => exact shift_bound h

variable {w k l : ℕ} {S : Signals σ} {header request}

theorem row_emits (a : (RingHost.headerCodec s).option.Easy w S k header)
    (b : (needCodec s).option.Easy w S l request) :
    (codec s).Emits w S
      ((RingHost.headerCodec s).option.len * k + (s.B (10^12) + 1) +
        ((needCodec s).option.len * l + (13 + 1))) (row header request) :=
  ((announce_fast s).optionElim.comp a).add ((demand_fast s).optionElim.comp b)

theorem amount_digits (a : (RingHost.headerCodec s).option.Easy w S k header) :
    Digits w S ((RingHost.headerCodec s).option.len * k + (s.B (10^11) + 1)) (amount header) :=
  ((shift_easy s).optionElim 0).comp a

theorem row_fast (a : (RingHost.headerCodec s).option.Easy w S (s.B (10^498)) header)
    (b : (needCodec s).option.Easy w S (s.B (10^498)) request) :
    (codec s).Emits w S (s.B (10^499)) (row header request) := by
  exact (row_emits a b).mono (by
    diag_bound s [(RingHost.fast_headerCodec s (w:=w)).option.len_le, (fast_need (w:=w) s).option.len_le])

theorem amount_fast (a : (RingHost.headerCodec s).option.Easy w S (s.B (10^498)) header) :
    Digits w S (s.B (10^499)) (amount header) := by
  exact (amount_digits a).mono (by diag_bound s [(RingHost.fast_headerCodec s (w:=w)).option.len_le])

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end
