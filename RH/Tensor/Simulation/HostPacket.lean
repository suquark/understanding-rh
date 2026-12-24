module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.HostCargo
public import RH.Tensor.Grammar.DSLLift
public import RH.Tensor.Simulation.HostCodec
import RH.Tactics.Diagonal

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the array of ordinary row names be sorted (thus summing
  effectively over multisets) and that the charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans, including ordering, amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  A site supplies credit for its true input bit. At each boundary between
  ordinary slots, the signed difference of row names checks their order.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

/-- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

/-- A row name uses the available row bits plus one spare bit for the blank.
The queue comparison never needs the script or the posted amounts. -/
def RowCode := Fin (arity s + 1) → Bool
abbrev rowCodec : Codec (RowCode s) := word (Fin (arity s + 1))
instance : LinearOrder (RowCode s) := (rowCodec s).order

theorem fast_rowCodec (w : ℕ) : (rowCodec s).Fast w (arity s + 1) :=
  fast_word_fin w _

structure Payload where
  label : RowCode s
  wt : Weight
  notes : Notes s

def payloadEquiv : Payload s ≃ RowCode s × Weight × Notes s where
  toFun a := (a.label, a.wt, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((rowCodec s).prod ((signed 0).prod
    (notesCodec s))).equiv (payloadEquiv s)

/-- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/-- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/-- Width for the permission test. -/
abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom

theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_rowCodec s w).prod ((fast_signed 0).prod hn)
  (hh.equiv (payloadEquiv s)).mono (by diag_bound s)

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by diag_bound s)

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by diag_bound s)

def requests := JointPairs.count (dataCodec s) (testBudget s)

theorem requests_le : requests s ≤ s.B (10^710) := by
  refine (JointPairs.count_le (dataCodec s) (testBudget s)).trans ?_
  diag_bound s [(fast_data s 0).len_le]

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    diag_bound s [requests_le s]
  diag_bound s [h]

/-- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    diag_bound s)

variable {s}

def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/-- The row names in the ordinary positions. -/
def ordinary (u : Plan s) : Block (qh s) (RowCode s) :=
  fun j => (u (some j)).body.label

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

/-- The permitted addresses u are fixed by a listing. The bits in
the exterior headers still vary with the argument x. -/
def PermittedAt (u x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed u (tag (header x i p) a) (v p a)

structure AdmissibleAt (u x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : PermittedAt u x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat

def scoreAt (u x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // AdmissibleAt u x i v}, weights v.val

/-- On the diagonal, an input bit also permits its own address. -/
abbrev Permitted (x : s.Input) := PermittedAt x x
abbrev Admissible (x : s.Input) := AdmissibleAt x x
def score (x : s.Input) (i : s.Pin) := scoreAt x x i

theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

/-! ## Casting admissibility as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin (requests s)

/-- Notes and permission requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr j => ⟨.inr (.inl (request t u j)), oneAmt⟩

/-- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inl h.1), if h.2.1 then credit else zeroAmt⟩

/-- Each row contributes its name as an integer to the right border,
and the negative of that integer to the left. At an interior border the
total is nonpositive exactly when the two names are in order. -/
def rank (r : RowCode s) : ℕ := ((rowCodec s).encNat r).val

theorem rank_bound (r : RowCode s) : rank r ≤ 2 ^ span s := by
  refine ((rowCodec s).encNat r).isLt.le.trans (Nat.pow_le_pow_right (by decide) ?_)
  exact (fast_rowCodec s 0).len_le.trans (by diag_bound s)

abbrev Place (s : Scale) := Pos (s.L + qh s)

def debit (j : Place s) (r : RowCode s) : Letter s :=
  ⟨.inr (.inr j.castSucc), ⟨-(rank r : ℤ), by simpa using rank_bound r⟩⟩

def send (j : Place s) (r : RowCode s) : Letter s :=
  ⟨.inr (.inr j.succ), if j.val+1 = 2^(s.L + qh s) then zeroAmt else
    ⟨rank r, by simpa using rank_bound r⟩⟩

abbrev AllPosts (s : Scale) :=
  Option ((Seat s × Posts s) ⊕ (Pos (qh s) ⊕ Pos (qh s)))

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (.inl (a, j)) => post (tag h a) (u a) j
  | some (.inr (.inl j)) => debit (slot s _ (h.1,j)) (ordinary u j)
  | some (.inr (.inr j)) => send (slot s _ (h.1,j)) (ordinary u j)

def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [AllPosts, Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
      Pos, Fintype.card_fin, pow_ch, pow_qh]
    diag_bound s [requests_le s]))

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl (fun _ => false)), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ((∑ a, ∑ j, charge (post (tag h a) (u a) j) d) +
        ((∑ j, charge (debit (slot s _ (h.1, j)) (ordinary u j)) d) +
         (∑ j, charge (send (slot s _ (h.1, j)) (ordinary u j)) d))) := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [debit, send, give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inl q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [debit, send, Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    exact if_congr Iff.rfl rfl rfl

theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  diag_bound s [requests_le s]

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inl q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

private theorem balance_border (q : Border s) :
    balance x i v (.inr (.inr q)) =
      (∑ j : Place s, if q = j.castSucc then -(rank (queue v j) : ℤ) else 0) +
      (∑ j : Place s, if q = j.succ then
        (if j.val+1 = 2^(s.L + qh s) then 0 else (rank (queue v j) : ℤ)) else 0) := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [← (slot s (qh s)).sum_comp, ← (slot s (qh s)).sum_comp
    (fun j => if q = j.succ then
        (if j.val+1 = 2^(s.L + qh s) then 0 else (rank (queue v j) : ℤ)) else 0)]
  have out (j : Place s) (r : RowCode s) : (send j r).amt.val =
      if j.val+1 = 2^(s.L + qh s) then 0 else (rank r : ℤ) := by
    by_cases e : j.val + 1 = 2^(s.L + qh s) <;> simp [send, e, zeroAmt]
  have addr (j : Place s) (r : RowCode s) : (send j r).addr = .inr (.inr j.succ) := rfl
  simp [give, post, debit, addr, out, charge, postAt_apply, Fintype.sum_prod_type,
    queue, flatten_slot, header, Finset.sum_add_distrib]

private theorem sorted_iff :
    Monotone (queue v) ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  rw [← monotone_prev, Fin.forall_fin_succ']
  have top : ∀ j : Place s, 2^(s.L + qh s) ≠ j.val := fun j => j.isLt.ne'
  have last : balance x i v (.inr (.inr (Fin.last _))) ≤ 0 := by
    rw [balance_border]
    simp [Fin.ext_iff, top]
    exact Finset.sum_nonpos fun j _ => by split <;> simp_all
  rw [and_iff_left last]
  refine forall_congr' fun j => ?_
  rw [balance_border]
  simp only [Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases he : j.val = 0
  · have nz (r : Place s) : j.castSucc ≠ r.succ := fun h => by
      have e := congrArg Fin.val h
      simp [he] at e
    simp [he, nz]
  · have e : j.castSucc = (prev j).succ := Fin.ext (by simp [prev, he]; omega)
    have e' : (prev j).val+1 ≠ 2^(s.L + qh s) := by
      rw [← show j.val = (prev j).val+1 from congrArg Fin.val e]
      exact j.isLt.ne
    rw [e]
    simp [e', he]
    rfl

theorem admissible_iff :
    Admissible x i v ↔ Fits (cargo x i v) := by
  change _ ↔ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    rintro (b|q|q)
    · rw [balance_box]; exact h.box _
    · exact (permitted_iff ..).mp h.permitted q
    · exact (sorted_iff ..).mp h.sorted q
  · intro h
    exact ⟨(permitted_iff ..).mpr fun q => h (.inr (.inl q)),
      (sorted_iff ..).mpr fun q => h (.inr (.inr q)),
      fun b => by rw [← balance_box x i]; exact h (.inl b)⟩

end

/-! ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (rowCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff]
  rfl

theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inl.inr, .const _⟩

variable {h : σ → s.Header} {u : σ → Plan s}

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (rowCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply (some j))).1).1)

theorem easy_raw (hh : s.headerCodec.Easy w S 0 h)
    (hu : (planCodec s).Easy w S 0 u) (j) :
    (letterCodec s).Easy w S (Cargo.writeCost s) (fun a => raw (h a) (u a) j) := by
  have hc : 1 ≤ Cargo.writeCost s := by unfold Cargo.writeCost; diag_bound s
  have hs (i : Pos (qh s)) : NDigits w S 0
      (fun a => (slot s _ ((h a).1, i)).val) := bit_slot hh.fst i
  have hr (i : Pos (qh s)) : Digits w S 0
      (fun a => (rank (ordinary (u a) i) : ℤ)) := ((easy_ordinary hu).apply i).encNat.fin_val.cast
  have bd (i : Pos (qh s)) (a : σ) :
      (rank (ordinary (u a) i) : ℤ).natAbs ≤ 2^span s := rank_bound _
  rcases j with (_ | ⟨a,j⟩ | j | j)
  · exact (easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inl.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩).mono hc
  · have ht : s.headerCodec.option.Easy w S 0 (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.zero_le _)
  · refine easy_letter_iff.mpr ⟨.inr (.inr (easy_fin_iff.mpr ((hs j).mono (Nat.zero_le _)))), ?_⟩
    exact easy_signed_iff.mpr (((hr j).neg _ (bd j)).mono (by unfold Cargo.writeCost; diag_bound s))
  · have ub (a : σ) : (slot s _ ((h a).1, j)).val + 1 ≤ 2^(s.L + qh s) :=
      (slot s _ ((h a).1,j)).isLt
    have ha := (hs j).add (.const (k := 0) 1) _ ub
    have he := ha.eq (.const (k := 0) _) _ ub (fun _ => le_rfl)
    refine easy_letter_iff.mpr ⟨.inr (.inr (easy_fin_iff.mpr (ha.mono ?_))), ?_⟩
    · unfold Cargo.writeCost qh
      diag_bound s
    · exact (Easy.ite he (.const (k := 0) zeroAmt)
        (easy_signed_iff.mpr (hr j))).mono (by unfold Cargo.writeCost qh; diag_bound s)

theorem easy_letters (hh : s.headerCodec.Easy w S 0 h)
    (hu : (planCodec s).Easy w S 0 u) :
    (blockCodec _ (letterCodec s)).Easy w S (Cargo.writeCost s) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (2*peak)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      diag_bound s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
