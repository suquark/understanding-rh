module
public import RH.Tensor.Regroup.Public
public import RH.Tensor.Simulation.RingWeave
public import RH.Tensor.Simulation.RingCodec

/-! Each of the N*L site panels provides one request per header bit.
The root announces the site, its prescribed bit and the common pin.
The origin contributes the exterior shift exactly once. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical

abbrev Need (s : Scale) := RingHost.Site s × Fin (RingHost.headerLen s) × Bool
variable {s : Scale}

def label (h : RingHost.Header s) := (h.1, h.2.1)
def pin (h : RingHost.Header s) := h.2.2
def atOrigin (h : RingHost.Header s) : Prop := h.1 = RingHost.origin s
def shift (h : RingHost.Header s) : ℤ := if atOrigin h then RingHost.shift s (pin h) else 0

def bit (h : RingHost.Header s) (a : Fin (RingHost.headerLen s)) : Need s := (h.1,a,RingHost.headerBit s h a)
def bits (h : RingHost.Header s) : Multiset (Need s) := Multiset.tab (bit h)
def heads (x : s.Input) (i : s.Pin) : Multiset (RingHost.Header s) :=
  Multiset.tab (fun p => (p,RingHost.input x p,i))

structure Checked (x : s.Input) (H : Multiset (RingHost.Header s)) (R : Multiset (Need s)) : Prop where
  inputs : H.map label = Multiset.tab (fun p => (p,RingHost.input x p))
  common : H.map pin = (s.N*s.L) • ((H.filter atOrigin).map pin)
  requests : R = H.bind bits

theorem header_pos (s : Scale) : 0 < RingHost.headerLen s := by
  rw [RingHost.headerLen, RingHost.headerCodec, Codec.len_prod, Codec.len_prod,
    Codec.len_prod, Codec.len_bool]
  omega

def zero (s : Scale) : Fin (RingHost.headerLen s) := ⟨0,header_pos s⟩

variable {x : s.Input} {H : Multiset (RingHost.Header s)} {R : Multiset (Need s)}

theorem card_heads (x : s.Input) (i : s.Pin) : (heads x i).card = s.N*s.L := by
  simp [heads,Multiset.card_tab,RingHost.Site,Scale.pid,Scale.N]

theorem inputs_card (h : Checked x H R) : H.card = s.N*s.L := by
  simpa [Multiset.card_tab,RingHost.Site,Scale.pid,Scale.N] using congrArg Multiset.card h.inputs

theorem requests_card (h : Checked x H R) : R.card = s.N*s.L * RingHost.headerLen s := by
  rw [h.requests, Multiset.card_bind]
  simp only [Function.comp_def, bits, Multiset.card_tab, Nat.card_fin]
  change ((H.map (Function.const _ (RingHost.headerLen s))).sum) = _
  rw [Multiset.map_const, Multiset.sum_replicate, smul_eq_mul, inputs_card h]

theorem Checked.uniform (h : Checked x H R) :
    ∃ i, ∀ a ∈ H, pin a = i := by
  have hn : H ≠ 0 := by
    intro hs
    exact (Nat.mul_pos s.N_pos s.L_pos).ne ((inputs_card h).symm.trans (by rw [hs]; rfl)).symm
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hn
  have hp : pin a ∈ H.map pin := Multiset.mem_map.mpr ⟨a,ha,rfl⟩
  have card : (H.map pin).card = s.N*s.L := by rw [Multiset.card_map,inputs_card h]
  have all : (H.map pin).count (pin a) = (H.map pin).card := by
    refine le_antisymm (Multiset.count_le_card ..) ?_
    rw [card,h.common,Multiset.count_nsmul]
    rw [h.common,Multiset.mem_nsmul] at hp
    exact Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr hp.2)
  exact ⟨pin a,fun r hr =>
    (Multiset.count_eq_card.mp all _ (Multiset.mem_map.mpr ⟨r,hr,rfl⟩)).symm⟩

theorem Checked.canonical (h : Checked x H R) : ∃! i, H = heads x i := by
  obtain ⟨i,hi⟩ := h.uniform
  let put (u : RingHost.Site s × Bool) : RingHost.Header s := (u.1,u.2,i)
  have restore : (H.map label).map put = H := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr (f := put ∘ label) (g := id) rfl ?_).trans (Multiset.map_id _)
    exact fun a ha => Prod.ext rfl (Prod.ext rfl (hi a ha).symm)
  refine ⟨i,?_,?_⟩
  · rw [← restore, h.inputs, Multiset.map_tab]
    rfl
  · intro j hj
    exact hi (RingHost.origin s,RingHost.input x (RingHost.origin s),j) (hj ▸ Multiset.mem_tab.mpr ⟨RingHost.origin s,rfl⟩)

theorem heads_shift (x : s.Input) (i : s.Pin) :
    ((heads x i).map shift).sum = RingHost.shift s i := by
  rw [heads, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_eq_single_of_mem (RingHost.origin s) (Finset.mem_univ _)]
  · simp [shift,atOrigin,pin]
  · exact fun p _ hp => ite_eq_right hp

theorem heads_checked (x : s.Input) (i : s.Pin) :
    Checked x (heads x i) ((heads x i).bind bits) := by
  refine ⟨by rw [heads,Multiset.map_tab]; rfl,?_,rfl⟩
  have left : (heads x i).map pin = Multiset.replicate (s.N*s.L) i := by
    rw [← card_heads x i, ← Multiset.map_const]
    exact Multiset.map_congr rfl (by
      intro r hr
      rcases Multiset.mem_tab.mp hr with ⟨p,rfl⟩
      rfl)
  have right : (heads x i).filter atOrigin = {(RingHost.origin s,RingHost.input x (RingHost.origin s),i)} := by
    let keep : Multiset (RingHost.Header s) →+ Multiset (RingHost.Header s) :=
      { toFun := Multiset.filter atOrigin, map_zero' := by simp, map_add' := by intros; simp }
    change keep (Multiset.tab _) = _
    rw [Multiset.tab_eq_sum, map_sum, Finset.sum_eq_single_of_mem (RingHost.origin s) (Finset.mem_univ _)]
    · exact Multiset.filter_singleton _ |>.trans (ite_eq_left rfl)
    · exact fun p _ hp => (Multiset.filter_singleton _).trans (ite_eq_right hp)
  rw [left,right,Multiset.map_singleton,Multiset.nsmul_singleton]
  rfl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end

/-! Read the prescribed bit at a public header request and recognize
the initial terminal from the same projection to the original kit. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical
variable {s : Scale} {x : s.Input} {H : Multiset (RingHost.Header s)} {R : Multiset (Need s)}

def Checked.index (h : Checked x H R) : s.Pin := h.canonical.exists.choose

theorem Checked.eq (h : Checked x H R) : H = heads x h.index :=
  h.canonical.exists.choose_spec

theorem Checked.head_bit (h : Checked x H R) {p : RingHost.Site s} {a : Fin (RingHost.headerLen s)} {b : Bool}
    (hr : (p,a,b) ∈ R) : b = RingHost.headerBit s (p,RingHost.input x p,h.index) a := by
  rw [h.requests,h.eq] at hr
  obtain ⟨t,ht,hb⟩ := Multiset.mem_bind.mp hr
  obtain ⟨q,rfl⟩ := Multiset.mem_tab.mp ht
  obtain ⟨j,hj⟩ := Multiset.mem_tab.mp hb
  obtain ⟨rfl,rfl,rfl⟩ := (show q=p ∧ j=a ∧ RingHost.headerBit s (q,RingHost.input x q,h.index) j = b from by
    simpa only [bit,Prod.mk.injEq] using hj)
  rfl

theorem Checked.shift_eq (h : Checked x H R) : (H.map shift).sum = RingHost.shift s h.index :=
  (congrArg (fun m => (m.map shift).sum) h.eq).trans (heads_shift _ _)

theorem Checked.shift_bounds (h : Checked x H R) :
    -(s.D : ℤ) ≤ (H.map shift).sum ∧ (H.map shift).sum ≤ 0 := by
  rw [h.shift_eq]
  exact ⟨neg_le_neg (Int.ofNat_le.mpr (Nat.le_of_lt_succ h.index.1.isLt)),RingHost.shift_nonpos s _⟩

variable (B : RingHost.Bus s)

def head (r : B.Record) : Option (RingHost.Header s) :=
  if B.marked r.2 then some r.1 else none

def slot : Option (Fin (RingHost.arity s)) → Option (Fin (RingHost.headerLen s)) :=
  fun t => t.bind (Fin.addCases some (fun _ => none))

def need (r : B.Record) : Option (Need s) :=
  (slot (B.kit.terminal r.2)).map fun a => (r.1.1,a,B.kit.bit r.2)

theorem slot_iff {t : Option (Fin (RingHost.arity s))} {a : Fin (RingHost.headerLen s)} :
    slot t = some a ↔ t = some (RingHost.early s a) := by
  cases t with
  | none => simp [slot]
  | some t =>
    rcases RingHost.terminal_cases s t with ⟨i,rfl⟩|⟨i,j,rfl⟩
    · simp [slot,RingHost.early]
    · simp [slot,RingHost.early,RingHost.cable,RingHost.Network.cableTerm]
      intro h
      have e := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at e
      omega

theorem need_iff {r : B.Record} {p : RingHost.Site s} {a : Fin (RingHost.headerLen s)} {b : Bool} :
    need B r = some (p,a,b) ↔ B.kit.terminal r.2 = some (RingHost.early s a) ∧
      r.1.1 = p ∧ B.kit.bit r.2 = b := by
  rw [need,Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,hj,eq⟩
    obtain ⟨hp,ha,hb⟩ := Prod.mk.inj (show (_,_) = (_,_) from eq) |>.imp_right Prod.mk.inj
    subst j
    exact ⟨slot_iff.mp hj,hp,hb⟩
  · rintro ⟨he,rfl,rfl⟩
    exact ⟨a,slot_iff.mpr he,rfl⟩

theorem heads_of_deal (t : B.Deal x) :
    (B.records t).filterMap (head B) = heads x t.1.1 := by
  have eq (m : Multiset B.Record) :
      m.filterMap (head B) = (m.filter fun r => B.marked r.2).map Prod.fst := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => cases ha : B.marked a.2 <;> simp [head,ha,ih]
  rw [eq]
  exact B.marks t id

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end

/-! The terminals of one valid site configuration supply exactly one
row for each prescribed header bit. The argument uses the original
panel and does not assume that any new grouping exists. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
open scoped Classical
variable {s : Scale} {x : s.Input} (B : RingHost.Bus s)

private theorem count_some {A D : Type} [DecidableEq D] (m : Multiset A) (f : A → Option D) (d : D) :
    (m.filterMap f).count d = (m.map f).count (some d) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    cases he : f a <;> simp [he,ih,Multiset.count_cons]

private theorem bits_of_site (t : B.Deal x) (p : RingHost.Site s) :
    (((t.2 p).rows.map (Prod.mk (RingHost.header x t.1.1 p))).filterMap (need B)) =
      bits (RingHost.header x t.1.1 p) := by
  let f := RingHost.header x t.1.1 p
  obtain ⟨V,_,r,hr⟩ := Multiset.exists_tab (t.2 p).rows
  have ok := (t.2 p).valid
  obtain ⟨G,hm⟩ := ok.exists_match hr
  have pan := (ok.sound hr hm).2
  have he (v : V) (a : Fin (RingHost.headerLen s)) (ha : B.kit.terminal (r v) = some (RingHost.early s a)) :
      B.kit.bit (r v) = RingHost.headerBit s f a :=
    (ok.exposes _ (hr ▸ Multiset.mem_tab.mpr ⟨v,rfl⟩) _ ha).trans (RingHost.ask_early s _ a)
  apply Multiset.ext.mpr
  rintro ⟨q,a,b⟩
  rw [←hr, Multiset.map_tab, count_some, Multiset.map_tab]
  have h (v : V) : need B (f,r v) = some (q,a,b) ↔
      B.kit.terminal (r v) = some (RingHost.early s a) ∧ bit f a = (q,a,b) := by
    rw [need_iff]
    constructor
    · rintro ⟨ht,rfl,hb⟩
      exact ⟨ht,Prod.ext rfl (Prod.ext rfl ((he _ _ ht).symm.trans hb))⟩
    · rintro ⟨ht,e⟩
      exact ⟨ht,congrArg Prod.fst e,(he _ _ ht).trans (congrArg (fun u => u.2.2) e)⟩
  by_cases e : bit f a = (q,a,b)
  · have h1 : (bits f).count (q,a,b) = 1 :=
      Multiset.count_eq_one_of_mem (Multiset.nodup_tab.mpr (fun i j he =>
        congrArg (fun u : Need s => u.2.1) he)) (Multiset.mem_tab.mpr ⟨a,e⟩)
    rw [h1, Multiset.count_tab, Nat.card_eq_one_iff_unique]
    obtain ⟨v,hv,uniq⟩ := pan.each (RingHost.early s a)
    refine ⟨⟨fun i j => Subtype.ext ((uniq _ ((h i).mp i.property).1).trans
      (uniq _ ((h j).mp j.property).1).symm)⟩,⟨⟨v,(h v).mpr ⟨hv,e⟩⟩⟩⟩
  · refine (Multiset.count_eq_zero.mpr ?_).trans (Multiset.count_eq_zero.mpr ?_).symm
    · intro hm
      obtain ⟨v,hv⟩ := Multiset.mem_tab.mp hm
      exact e ((h v).mp hv).2
    · intro hm
      obtain ⟨j,hj⟩ := Multiset.mem_tab.mp hm
      have he : j = a := congrArg (fun u : Need s => u.2.1) hj
      exact e (he ▸ hj)

theorem needs_of_deal (t : B.Deal x) :
    (B.records t).filterMap (need B) = (heads x t.1.1).bind bits := by
  let ask : Multiset B.Record →+ Multiset (Need s) :=
    { toFun := Multiset.filterMap (need B),map_zero' := by simp,map_add' := by intros; simp }
  change ask (B.records t) = _
  rw [RingHost.Bus.records, map_sum, heads, Multiset.bind, Multiset.map_tab]
  change _ = (Multiset.tab fun p => bits (RingHost.header x t.1.1 p)).sum
  rw [Multiset.sum_tab]
  exact Finset.sum_congr rfl fun p _ => bits_of_site B t p

theorem checked_deal (t : B.Deal x) :
    Checked x ((B.records t).filterMap (head B)) ((B.records t).filterMap (need B)) := by
  rw [heads_of_deal,needs_of_deal]
  exact heads_checked _ _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicHead
end
end
