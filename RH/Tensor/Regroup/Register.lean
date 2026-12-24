module
public import RH.Tensor.Regroup.CostBounds
public import RH.Tensor.Regroup.ReportCodec
public import RH.Tensor.Regroup.LabelCost
public import RH.Tensor.Regroup.EdgeCodec

/-! Only the first summand carries a tile letter, a root or a shift.
Each auxiliary row grants one station rank at the main key of its part.
The display itself requests all three neighbour ranks. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.PublicRows
open Params
open scoped Classical
set_option exponentiation.threshold 6000
set_option synthInstance.maxSize 2048

local instance siteOrder {s : Scale} : LinearOrder (RingHost.Site s) := RingHost.siteOrder s

section
abbrev Grant (s : Scale) := PublicLabels.Grant (Full s) (RingHost.Site s) (cap s)
abbrev Extra (s : Scale) := Multiset (Grant s)
abbrev Row {s : Scale} (B : RingHost.Bus s) := Display B ⊕ Grant s
abbrev Bill (s : Scale) := PublicLabels.Bill (Full s) (RingHost.Site s) (cap s)
abbrev Coord {s : Scale} (B : RingHost.Bus s) :=
  (Key s ⊕ Key s) ⊕ Bill s ⊕ PublicHead.Coord s ⊕ Edges.Coord B ⊕ Unit ⊕ Unit

abbrev size (s : Scale) := terminals posts s * Register.fuel s
variable {s : Scale} {B : RingHost.Bus s}

def key : Row B → Key s :=
  Sum.elim Display.key (fun r => (PublicLabels.rowKey r,none))

def root : Row B → Bool := Sum.elim Display.root (fun _ => false)
def tag : Row B → Option (Label B) :=
  Sum.elim (fun u => some (some u.letter)) (fun _ => none)
def exponent : Row B → ℤ := Sum.elim (PublicHead.amount Display.head) (fun _ => 0)

def rank : Row B → Bill s → ℤ :=
  Sum.elim Display.rankFee (PublicLabels.rowFee (terminals Mark.last s))

def headers : Row B → PublicHead.Coord s → ℤ :=
  Sum.elim (PublicHead.row Display.head Display.need) (fun _ => 0)

def cuts : Row B → Edges.Coord B → ℤ := Sum.elim Edges.row (fun _ => 0)
def errors : Row B → Unit → ℤ :=
  Sum.elim (fun u => PublicLabels.error u.Printed) (fun _ => 0)
def copies : Row B → Unit → ℤ := Sum.elim (fun _ _ => 1) (fun _ => 0)

def charge (r : Row B) : Coord B → ℤ :=
  Sum.elim (ticket key root (size s) r) (Sum.elim (rank r) (Sum.elim (headers r)
    (Sum.elim (cuts r) (Sum.elim (errors r) (copies r)))))

def exterior (p : s.pid) (b : Bool) : Coord B → ℤ :=
  Sum.elim 0 (Sum.elim 0 (Sum.elim (PublicHead.both (PublicHead.external p b))
    (Sum.elim 0 (Sum.elim 0 (fun _ => -(s.B posts:ℤ))))))

def threshold (B : RingHost.Bus s) : Coord B → Bool :=
  Sum.elim limit (Sum.elim PublicLabels.threshold (fun _ => false))

abbrev soup (B : RingHost.Bus s) : Soup s where
  Row := Row B
  Coord := Coord B
  Key := Key s
  key := key
  cap := size s
  charge := charge
  extCharge := exterior
  threshold := threshold B
  exp := exponent
  weight _ := 1
  weight_bound _ := by simp

abbrev register (B : RingHost.Bus s) : Register s where
  Y := Label B
  data := soup B
  nonemptyKey := ⟨((RingHost.origin s,⟨0,Nat.pow_pos (by decide)⟩),none)⟩
  root := root
  tag := tag

end

/-! Separate the two summands without ordering the rows. Repeated
records retain their multiplicity both on reconstruction and when
the displayed letters at one key are read. -/

section
variable {s : Scale} {B : RingHost.Bus s}

def pack (m : Multiset (Display B)) (z : Extra s) : Multiset (Row B) :=
  m.map Sum.inl + z.map Sum.inr

def shown (q : Multiset (Row B)) : Multiset (Display B) :=
  q.filterMap Sum.getLeft?

def aux (q : Multiset (Row B)) : Extra s := q.filterMap Sum.getRight?

private theorem no_hits {A C : Type} (q : Multiset A) :
    q.filterMap (fun _ => (none : Option C)) = 0 := by
  induction q using Multiset.induction_on <;> simp_all

private theorem all_hits {A C : Type} (q : Multiset A) (f : A → C) :
    q.filterMap (fun a => some (f a)) = q.map f := by
  induction q using Multiset.induction_on <;> simp_all

variable (m : Multiset (Display B)) (z : Extra s) (k : Key s)

@[simp] theorem shown_pack : shown (pack m z) = m := by
  simp [pack,shown,Multiset.filterMap_map,Function.comp_def,no_hits]

theorem recover (q : Multiset (Row B)) : pack (shown q) (aux q) = q := by
  induction q using Multiset.induction_on with
  | empty => simp [pack,shown,aux]
  | cons r q ih =>
    rcases r with r|r <;>
      simpa [pack,shown,aux,Multiset.filterMap_cons] using ih

theorem length_pack : (pack m z).card = m.card + z.card := by
  simp [pack]

theorem shift_pack : (soup B).exponent (pack m z) = printedShift m := by
  rw [printedShift,← PublicHead.amount_eq]
  simp [Soup.exponent,soup,pack,exponent,Multiset.map_map,Function.comp_def]

theorem labels_pack : ((pack m z).filterMap tag).card = m.card := by
  simp [pack,tag,Multiset.filterMap_map,Function.comp_def,no_hits,all_hits]

private theorem fiber_cons {R K : Type} (f : R → K) (r : R) (q : Multiset R) (k : K) :
    Jobs.fiber f (r ::ₘ q) k = if f r = k then r ::ₘ Jobs.fiber f q k else Jobs.fiber f q k := by
  by_cases h : f r = k <;> simp [Jobs.fiber,h]

private theorem roots_cons {R K : Type} (f : R → K) (g : R → Bool)
    (r : R) (q : Multiset R) (k : K) :
    roots f g (r ::ₘ q) k = roots f g q k + if f r = k ∧ g r then 1 else 0 := by
  rw [roots,roots,fiber_cons]
  by_cases h : f r = k <;> cases e : g r <;> simp [h,e]

private theorem shown_cons (u : Display B) (q : Multiset (Row B)) :
    shown (.inl u ::ₘ q) = u ::ₘ shown q := by simp [shown]

theorem roots_eq (q : Multiset (Row B)) :
    roots key root q k = roots Display.key Display.root (shown q) k := by
  induction q using Multiset.induction_on with
  | empty => simp [shown,roots]
  | cons r q ih =>
    rcases r with u | r
    · rw [roots_cons,ih,shown_cons,roots_cons]
      rfl
    · rw [roots_cons,ih]
      simp [root,shown,Multiset.filterMap_cons]

theorem roots_pack :
    roots key root (pack m z) k = roots Display.key Display.root m k := by
  rw [roots_eq,shown_pack]

theorem display_eq (q : Multiset (Row B)) :
    (register B).display q k = showAt (shown q) k := by
  change (Jobs.fiber key q k).filterMap tag = _
  induction q using Multiset.induction_on with
  | empty => simp [shown,showAt]
  | cons r q ih =>
    rcases r with u | r
    · rw [fiber_cons,shown_cons,showAt,fiber_cons]
      by_cases e : u.key = k <;>
        simpa [key,tag,showAt,shown,e,Multiset.filterMap_cons] using ih
    · rw [fiber_cons]
      by_cases e : key (.inr r : Row B) = k <;>
        simpa [tag,shown,e,Multiset.filterMap_cons] using ih

end

/-! The six families of coordinates check the roots, the rank requests,
the input headers, the two kinds of cut edges, the local display tests
and the number of displays. The last allowance is shared over the
original addresses, with no multiplier for the bit positions. -/

section
variable {s : Scale} {B : RingHost.Bus s}

def Tested (x : s.Input) (q : Multiset (Row B)) : Prop :=
  ∀ d, (soup B).charges q d + ∑ p, (soup B).extCharge p (x p) d ≤
    ((soup B).threshold d).toNat

private theorem expanded (x : s.Input) (q : Multiset (Row B)) :
    Tested x q ↔
    (∀ d, (q.map (ticket key root (size s))).sum d ≤ (limit d).toNat) ∧
    (∀ d, (q.map rank).sum d ≤ (PublicLabels.threshold d).toNat) ∧
    (∀ d, (q.map headers).sum d + ∑ p, PublicHead.both (PublicHead.external p (x p)) d ≤ 0) ∧
    (∀ d, (q.map cuts).sum d ≤ ((Edges.limit B d).toNat:ℤ)) ∧
    (q.map errors).sum () ≤ 0 ∧
    (q.map copies).sum () ≤ (terminals posts s:ℤ) := by
  have card : Fintype.card s.pid = s.N := by simp [Scale.pid,Scale.N]
  have singleton (P : Unit → Prop) : (∀ u, P u) ↔ P () := ⟨fun h => h (),fun h _ => h⟩
  simp only [Tested,soup,Soup.charges,charge,threshold,exterior,Edges.limit,Sum.forall,
    Sum.elim_inl,Sum.elim_inr,Pi.multiset_sum_apply,Multiset.map_map,Function.comp_def,
    Bool.toNat_false,Nat.cast_zero,Pi.zero_apply,Finset.sum_const_zero,add_zero,
    singleton,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,terminals,Nat.cast_mul,mul_zero,
    mul_neg,← sub_eq_add_neg,sub_nonpos]

def BillOK (m : Multiset (Display B)) (z : Extra s) :=
  PublicLabels.Billed (RingHost.near s) (terminals Mark.last s) (m.bind Display.requests) z

variable (m : Multiset (Display B)) (z : Extra s)

theorem ranks_pack :
    (∀ d, ((pack m z).map rank).sum d ≤ (PublicLabels.threshold d).toNat) ↔ BillOK m z := by
  simp only [pack,rank,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Display.sum_rankFee,BillOK,PublicLabels.Billed]

private theorem errors_zero :
    ((m.map (fun u => PublicLabels.error u.Printed)).sum ()) ≤ 0 ↔ ∀ u ∈ m, u.Printed := by
  have h (v : Multiset (Display B)) :
      0 ≤ ((v.map (fun u => PublicLabels.error u.Printed)).sum ()) := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons r v ih =>
      by_cases h : r.Printed <;>
        simp only [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,PublicLabels.error] <;>
        split <;> omega
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Multiset.forall_mem_cons]
    by_cases hu : u.Printed
    · simpa only [PublicLabels.error,hu,ite_true,zero_add,true_and] using ih
    · rw [PublicLabels.error,ite_eq_right hu]
      have := h m
      simp only [hu,false_and,iff_false]
      omega

theorem tested_pack (x : s.Input) :
    Tested x (pack m z) ↔
      (∀ d, ((pack m z).map (ticket key root (size s))).sum d ≤ (limit d).toNat) ∧
      BillOK m z ∧
      PublicHead.Checked x (m.filterMap Display.head) (m.filterMap Display.need) ∧
      (InBal (m.bind (fun u => Multiset.tab (fun i => (u.here i,u.there i)))) ∧
        ∀ κ, Bal Env.sock (badAt m κ)) ∧
      (∀ u ∈ m, u.Printed) ∧ m.card ≤ terminals posts s := by
  rw [expanded,ranks_pack,← PublicHead.row_iff,← Edges.row_iff,← errors_zero]
  simp [pack,headers,cuts,errors,copies,Multiset.map_map,Function.comp_def]

end

/-! Every auxiliary key is a part name followed by none. The representative
rows cover exactly the part names in the displays. The root test therefore
forces every main key to occur among the displays themselves. -/

section
variable {s : Scale} {B : RingHost.Bus s} {m : Multiset (Display B)} {z : Extra s}

def main (κ : Full s) : Key s := (κ,none)

theorem key_mem (h : BillOK m z) (k : Key s) :
    k ∈ (pack m z).map key ↔
      k ∈ m.map Display.key ∨ ∃ κ ∈ m.map Display.part, main κ = k := by
  have paid := (PublicLabels.paid_iff_bill (RingHost.near s)).mpr h
  have eq : (pack m z).map key = m.map Display.key + (z.map PublicLabels.rowKey).map main := by
    rw [pack,Multiset.map_add,Multiset.map_map,Multiset.map_map,Multiset.map_map]
    rfl
  rw [eq,Multiset.mem_add]
  refine or_congr Iff.rfl ?_
  rw [Multiset.mem_map]
  simp only [Display.row_keys paid]

theorem key_iff (h : BillOK m z)
    (cover : ∀ κ ∈ m.map Display.part, (κ,none) ∈ m.map Display.key) (k : Key s) :
    k ∈ (pack m z).map key ↔ k ∈ m.map Display.key := by
  rw [key_mem h]
  refine or_iff_left_of_imp ?_
  rintro ⟨κ,hκ,rfl⟩
  exact cover κ hκ

theorem short_pack (h : BillOK m z) (hm : m.card ≤ terminals posts s) :
    (pack m z).card ≤ size s := by
  rw [length_pack]
  exact Display.total_small hm ((PublicLabels.paid_iff_bill (RingHost.near s)).mpr h)

theorem unique_roots (h : BillOK m z) (hm : m.card ≤ terminals posts s) :
    (∀ d, ((pack m z).map (ticket key root (size s))).sum d ≤ (limit d).toNat) ↔
      (∀ κ ∈ m.map Display.part, (κ,none) ∈ m.map Display.key) ∧
      (∀ k ∈ m.map Display.key, roots Display.key Display.root m k = 1) := by
  rw [ticket_iff _ _ _ _ (short_pack h hm)]
  constructor
  · intro f
    constructor
    · intro κ hκ
      have eq := f (main κ) ((key_mem h _).mpr (.inr ⟨κ,hκ,rfl⟩))
      rw [roots_pack] at eq
      by_contra miss
      have empty : Jobs.fiber Display.key m (main κ) = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro u hu
        exact miss (Multiset.mem_map.mpr ⟨u,(Jobs.mem_fiber _).mp hu⟩)
      simp [roots,empty] at eq
    · intro k hk
      rw [← roots_pack m z k]
      exact f k ((key_mem h k).mpr (.inl hk))
  · rintro ⟨cover,f⟩ k hk
    rw [roots_pack]
    exact f k ((key_iff h cover k).mp hk)

theorem checked_pack (x : s.Input) (m : Multiset (Display B)) (z : Extra s) :
    Tested x (pack m z) ↔ Public x m ∧ BillOK m z := by
  rw [tested_pack]
  constructor
  · rintro ⟨one,bill,headers,⟨cut,bal⟩,printed,short⟩
    obtain ⟨cover,unit⟩ := (unique_roots bill short).mp one
    have paid := (PublicLabels.paid_iff_bill (RingHost.near s)).mpr bill
    have named := (PublicLabels.honest_iff (RingHost.near s)).mpr paid.valid
    exact ⟨⟨printed,short,cover,unit,named,headers,cut,bal⟩,bill⟩
  · rintro ⟨post,bill⟩
    exact ⟨(unique_roots bill post.short).mpr ⟨post.main,post.roots⟩,bill,post.heads,
      ⟨post.cuts,post.bal⟩,post.printed,post.short⟩

end

/-! The auxiliary multiset depends only on the displayed rows. If
two inputs admit the same displays they still give the same proposal.
The size and the exterior exponent bounds follow from the charges. -/

section
variable {s : Scale} {B : RingHost.Bus s} {x : s.Input} {q : Multiset (Row B)}

theorem unpack_test :
    Tested x q ↔ Public x (shown q) ∧ BillOK (shown q) (aux q) := by
  simpa only [recover] using checked_pack x (shown q) (aux q)

theorem shift_eq (q : Multiset (Row B)) :
    (soup B).exponent q = printedShift (shown q) := by
  simpa only [recover] using shift_pack (shown q) (aux q)

theorem complete (x : s.Input) (q : Multiset (Row B)) (h : Tested x q) :
    (soup B).Valid x q := by
  obtain ⟨post,bill⟩ := unpack_test.mp h
  have short := short_pack bill post.short
  rw [recover] at short
  obtain ⟨low,high⟩ := post.heads.shift_bounds
  exact ⟨short,low.trans_eq (shift_eq q).symm,(shift_eq q).trans_le high,h⟩

theorem valid_iff :
    (soup B).Valid x q ↔ Public x (shown q) ∧ BillOK (shown q) (aux q) :=
  Iff.trans ⟨fun h => h.charges,complete x q⟩ unpack_test

variable (B) (e : (register B).Proposal)

theorem proposed :
    (∃ x, Public x (shown e.val)) ∧ BillOK (shown e.val) (aux e.val) := by
  obtain ⟨x,hx⟩ := e.property
  obtain ⟨p,b⟩ := valid_iff.mp hx
  exact ⟨⟨x,p⟩,b⟩

def unwrap (e : (register B).Proposal) : Posted B :=
  ⟨shown e.val,(proposed B e).1⟩

theorem once : Function.Bijective (unwrap B) := by
  constructor
  · intro e f eq
    have shown_eq : shown e.val = shown f.val := congrArg Subtype.val eq
    have he := (PublicLabels.paid_iff_bill (RingHost.near s)).mpr (proposed B e).2
    have hf := (proposed B f).2
    rw [← shown_eq] at hf
    have same : aux e.val = aux f.val :=
      he.unique ((PublicLabels.paid_iff_bill (RingHost.near s)).mpr hf)
    apply Subtype.ext
    exact (recover e.val).symm.trans ((congrArg₂ pack shown_eq same).trans (recover f.val))
  · rintro ⟨m,x,hx⟩
    obtain ⟨z,hz,_⟩ := (Display.admissible hx.short).mp hx.ranks
    have ok := complete x (pack m z) ((checked_pack x m z).mpr ⟨hx,hz⟩)
    exact ⟨⟨pack m z,x,ok⟩, Subtype.ext (shown_pack m z)⟩

def rows : (register B).Proposal ≃ Posted B := Equiv.ofBijective _ (once B)

theorem check (x : s.Input) : (soup B).Valid x e.val ↔ Public x (rows B e).val :=
  valid_iff.trans (and_iff_left (proposed B e).2)

theorem support (k : Key s) : k ∈ e.val.map key ↔ k ∈ (rows B e).val.map Display.key := by
  obtain ⟨⟨_,post⟩,bill⟩ := proposed B e
  have h := key_iff bill post.main k
  rw [recover] at h
  exact h

def keys : (register B).Keys e ≃ Index (rows B e).val where
  toFun k := ⟨k.val,(support B e k.val).mp k.property⟩
  invFun k := ⟨k.val,(support B e k.val).mpr k.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem one (k : (register B).Keys e) :
    (((register B).atKey e.val k.val).filter
      (fun r => (register B).root r = true)).card = 1 := by
  obtain ⟨x,p⟩ := (proposed B e).1
  change roots key root e.val k.val = 1
  rw [roots_eq]
  exact p.roots _ ((support B e k.val).mp k.property)

theorem short : (e.val.filterMap (register B).tag).card ≤ terminals posts s := by
  have aux_eq := labels_pack (shown e.val) (aux e.val)
  rw [recover] at aux_eq
  obtain ⟨x,p⟩ := (proposed B e).1
  exact aux_eq.trans_le p.short

end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.PublicRows
end
end
