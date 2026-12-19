module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import Mathlib.Data.Set.Finite.Range

import Mathlib.Algebra.BigOperators.Fin

public import RH.Tensor.Simulation.PhaseBSlabs
public import RH.Tensor.Diagonal.SocketCharge

/-!
# Encoding a compressed job execution by a multiset of rows

Each key has one kit. Its sockets determine the packet count.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying one key,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of keys, will still have fast
*per-row* descriptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R

/-- Only endpoints occurring on a tile will be queried. -/
def endpoint (u : E.Tile × Port × Bool) : Σ n, (E.kit n).K :=
  let a := (E.kit u.1.1).sock u.1.2 u.2.1
  ⟨u.1.1, if u.2.2 then a.1 else a.2⟩

abbrev Color := ↥(Set.range E.endpoint)

instance : Finite E.Color := Set.finite_range _

theorem color_card : Nat.card E.Color ≤ Nat.card E.Tile * 8 :=
  (Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := E.endpoint))).trans
    (by simp [Nat.card_prod, Port])

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, (E.key r, (E.tile r).1) = (j.key, j.index) := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful Capsule.key E.key E.emit where
  tagged j v r h := congrArg Prod.fst (E.emit_tagged j v r h)
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

/-- A valid kit contributes once at each pair of a slot and a bit position. -/
theorem terminal_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (q : Slots n → Fin (tape s) → Bool → M) :
    (m.map fun r => (E.position ⟨n,r⟩).elim 0
      fun b => q (E.slot ⟨n, r⟩) b ((E.kit n).bit r)).sum =
      ∑ i, ∑ b, q i b (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, ∑ b,
        if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i b ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        cases z : E.position ⟨n, f a⟩ <;> simp [ite_and]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)

/-- The first bit position of each slot carries the packet. -/
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  have ha := E.terminal_sum v.valid
    (fun i b _ => if b = first s then g (j.packets i) else 0)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at ha
  refine Eq.trans ?_ ha
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  cases e : E.position ⟨j.index,r⟩ <;> simp [packet, tile, decorate, Anchor, e]
  split <;> simp_all

/-! ## Comparing whole packet words

In a slot with bits x_b the terminals contribute 2^b x_b. The first
terminal also subtracts the integer encoded on its packet. Both signs
must sum to nonpositive values, so equality of the two integers checks
the entire slot. No additional coordinate for a bit position is needed.
-/

abbrev Token (s : Scale) := Index s × Bool

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def digit {u} (b : Fin u) (z : Bool) : ℤ := 2^b.val * (z.toNat : ℤ)

private theorem join_bits {u : ℕ} (f : Fin u → Bool) :
    (∑ b, digit b (f b)) = Nat.ofBits f := by
  induction u with
  | zero => simp
  | succ n ih =>
    rw [Nat.ofBits_succ, Fin.sum_univ_succ, Int.natCast_add, Int.natCast_mul,
      ← ih (f ∘ Fin.succ), add_comm]
    simp [digit, Finset.mul_sum, pow_succ', mul_assoc]

def observed (t : E.Tile) : ℤ := (E.position t).elim 0 fun b => digit b (E.tileBit t)

def difference (r : E.Row) : ℤ :=
  E.observed (E.tile r) - if E.Anchor (E.tile r) then
    (Nat.ofBits (A.word (E.key r) (E.packet r)) : ℤ) else 0

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then Soup.signs (E.difference r) q.2 else 0

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

private theorem read_slot (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) (k : Index s) :
    Jobs.total (fun r => if k = E.address (E.tile r) then E.difference r else 0)
        (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      ((Nat.ofBits (fun b => x (terminal _ (i,b))) : ℤ) -
        Nat.ofBits (A.word j.key (j.packets i))) else 0 := by
  have hu := E.terminal_sum h fun i b z => if k = addressEmb _ i then
    digit b z - (if b = first s then (Nat.ofBits (A.word j.key (j.packets i)) : ℤ) else 0)
    else 0
  refine Eq.trans ?_ (hu.trans ?_)
  · change ((m.map (E.decorate j)).map _).sum = _
    rw [Multiset.map_map]
    congr 2
    funext r
    cases e : E.position ⟨j.index,r⟩ <;>
      simp [address, difference, observed, tile, tileBit, Anchor, packet, key, decorate, e]
    rename_i b
    by_cases hb : b = first s <;> simp [hb] <;> exact if_congr Iff.rfl rfl rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases he : k = addressEmb _ i <;> simp [he, Finset.sum_sub_distrib, join_bits]

theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  have he (v : Multiset E.Row) (k : Index s) :
      (∀ c, Jobs.total (fun r => E.token r (k,c)) v ≤ 0) ↔
      Jobs.total (fun r => if k = E.address (E.tile r) then E.difference r else 0) v = 0 := by
    let f r := if k = E.address (E.tile r) then E.difference r else 0
    have hn : (fun r => E.token r (k,false)) = fun r => -f r := by
      funext r
      by_cases h : k = E.address (E.tile r) <;> simp [token, Soup.signs, h, f]
    have hp : (fun r => E.token r (k,true)) = f := by
      funext r; simp [token, f, Soup.signs]
    rw [Bool.forall_bool, hn, hp]
    change (v.map (fun r => -f r)).sum ≤ 0 ∧ (v.map f).sum ≤ 0 ↔ (v.map f).sum = 0
    rw [Multiset.sum_map_neg]
    omega
  simp only [TokensPass, Prod.forall, he, E.read_slot j h]
  constructor
  · intro h
    funext t
    obtain ⟨⟨i,b⟩, rfl⟩ := (terminal _).surjective t
    have hit := h (addressEmb _ i)
    simp [EmbeddingLike.apply_eq_iff_eq, sub_eq_zero] at hit
    simpa [A.bits_terminal] using congrArg (fun n => Nat.testBit n b.val) hit
  · rintro rfl k
    simp [A.bits_terminal]

/-! ## Checking the knitting, on padded colors -/

def socket (t : E.Tile) (p : Port) : Socket E.Color :=
  (Set.rangeFactorization E.endpoint (t,p,true), Set.rangeFactorization E.endpoint (t,p,false))

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, bal_tab, bal_tab]
  refine exists_congr fun G => forall_congr' fun d => ?_
  simp [onPorts, he, socket, Prod.ext_iff, Subtype.ext_iff, endpoint]

theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp

/-- Each socket records the length. Restrict the matching to entries of
any one length. Each nonempty restriction must contain a root. At a given
key there is at most one root, so all packet counts agree. -/
private theorem same_length (g : V → E.Row) (hb : E.Balanced (Multiset.tab g))
    (hr : E.roots (Multiset.tab g) ≤ 1) :
    ∀ u v, (E.tile (g u)).1 = (E.tile (g v)).1 := by
  let len (v : V) := (E.tile (g v)).1
  let mark (v : V) := E.root (E.tile (g v)) = 1
  have atMost : (Finset.univ.filter mark).card ≤ 1 := by
    have h (v : V) : E.root (E.tile (g v)) = if mark v then 1 else 0 := by
      unfold mark root
      split <;> simp
    change ((Multiset.tab g).map _).sum ≤ (1 : ℤ) at hr
    rw [Multiset.map_tab, Multiset.sum_tab] at hr
    simp_rw [h] at hr
    rwa [Finset.sum_boole mark Finset.univ, Nat.cast_le_one] at hr
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have found (v : V) : ∃ u, mark u ∧ len u = len v := by
    let W := {a : V // len a = len v}
    let row (a : W) := g a.val
    have paired : E.Balanced (Multiset.tab row) := by
      refine bal_tab.mpr ⟨G.induce _, fun d => ?_⟩
      have hv := hm (d.1.val, d.2)
      have same : len (G.flip (d.1.val,d.2)).1 = len v :=
        (congrArg (fun o => o.1.val.1) hv).trans d.1.property
      rw [G.induce_flip_of_pos _ d same]
      exact hv
    choose f hf using show ∀ a : W, ∃ r, E.tile (row a) = ⟨len v,r⟩ from by
      intro a
      rw [show len v = (E.tile (row a)).1 from a.property.symm]
      exact ⟨_,rfl⟩
    by_contra! no
    have zero : E.roots (Multiset.tab row) = 0 := by
      change ((Multiset.tab row).map _).sum = _
      rw [Multiset.map_tab, Multiset.sum_tab]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h : E.root (E.tile (row a)) ≠ 1 := fun h => no _ h a.property
      exact ite_eq_right (fun ht => h (ite_eq_left ht))
    rw [E.roots_eq row f hf] at zero
    have : Nonempty W := ⟨⟨v,rfl⟩⟩
    obtain ⟨x,hx⟩ := (Knit.existsUnique_valid ((E.bal_iff row f hf).mp paired)
      (by omega) (by simp [← Multiset.card_eq_zero, Multiset.card_tab])).exists
    rw [hx.roots] at zero
    norm_num at zero
  intro u v
  obtain ⟨i,hi,iu⟩ := found u
  obtain ⟨j,hj,jv⟩ := found v
  have h : i = j := Finset.card_le_one_iff.mp atMost (by simpa using hi) (by simpa using hj)
  exact iu.symm.trans ((congrArg len h).trans jv)

theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal

theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]

theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩

/-- Decoding from the decorated rows.

1. Read the records at one key and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities.
-/
theorem decode (k : A.Key) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.key r = k) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, j.key = k ∧ ∃ v, E.emit j v = m := by
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  obtain ⟨_,hmem⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨a,_⟩ := Multiset.mem_tab.mp hmem
  let n := (E.tile (g a)).1
  choose f hf using show ∀ b, ∃ r, E.tile (g b) = ⟨n, r⟩ from by
    intro b
    rw [show n = (E.tile (g b)).1 from E.same_length g hb hr a b]
    exact ⟨_,rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (hp _ (Multiset.mem_tab.mpr ⟨a,rfl⟩)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
