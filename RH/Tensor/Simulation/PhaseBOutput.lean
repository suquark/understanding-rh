module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Simulation.PhaseBRows
public import RH.Tensor.Diagonal.Final
import RH.Tensor.Separation.SoupCalculus
import RH.Tactics.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are global.
All remaining checks use one group for each key. Socket balance and
the root bound already determine one packet count in each group.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid key fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total, Multiset.sum_tab, Finset.mul_sum]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Coord → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Coord) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

abbrev Small := Option E.C.D
abbrev Coord := A.Coord ⊕ E.Small ⊕ A.Key ⊕ (A.Key × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  match d with
  | none => E.unitCharge r
  | some a => E.mix r a (E.gate.slope a)

def offset (d : E.Small) : ℤ :=
  match d with
  | none => -(quota s : ℤ)
  | some a => -E.gate.limit a

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perLocal (r : E.Row) (u : A.Key × E.Local) :=
  if u.1 = E.key r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance and volume, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* socket and packet charges for that key from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := s.N * s.B (peak-gap/10)
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perLocal r)))
  extCharge a b := Sum.elim (A.extCharge a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.threshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

private theorem local_sums (m : Multiset E.Row) (k : A.Key) :
    E.roots (Jobs.fiber E.key m k) = Jobs.total (fun r => E.perKey r k) m ∧
    ∀ c, Jobs.total (fun r => E.check r c) (Jobs.fiber E.key m k) =
      Jobs.total (fun r => E.perLocal r (k,c)) m := by
  simp [roots, Jobs.total, Jobs.fiber, sum_filter_post, perKey, perLocal, postAt_apply,
    eq_comm (a := k)]

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.extCharge a (x a) c ≤
        (A.threshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      ∀ k, E.roots (Jobs.fiber E.key m k) ≤ 1 ∧ E.Good (Jobs.fiber E.key m k) := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, Good, Prod.forall,
    (E.local_sums m _).1, (E.local_sums m _).2, forall_and]
  rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.ChargesOK x m)
    (k : A.Key) (hne : Jobs.fiber E.key m k ≠ 0) :
    ∃ j, j.key = k ∧ ∃ v, E.emit j v = Jobs.fiber E.key m k := by
  obtain ⟨hr,hg⟩ := ((E.charges_iff x m).mp h).2.2 k
  exact E.decode k _ hne (fun _ h => ((Jobs.mem_fiber _).mp h).2) hr hg

/-! ### Validity of an aggregate -/

theorem local_checks (hd : Jobs.Distinct Capsule.key p) (k : A.Key) :
    E.roots (Jobs.fiber E.key (E.aggregate p v) k) ≤ 1 ∧
    E.Good (Jobs.fiber E.key (E.aggregate p v) k) := by
  by_cases h : ∃ j : p, j.val.key = k
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd, E.roots_emit]
    exact ⟨le_rfl, E.good_emit j.val (v j)⟩
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h)]
    simp [Good]

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, total_unit, total_blend,
    ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct Capsule.key p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, _⟩ => ⟨⟨hd, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, E.local_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct Capsule.key p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  have fit : volume s * s.B 1 ≤ s.N * s.B (peak-gap/10) := by diag_bound s
  exact ⟨(E.aggregate_size p v).trans_le (hs.trans fit),
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (fun m h => E.localize x m h.charges)
    (fun p h => h.distinct)
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod bool)

abbrev coordCodec : Codec E.Coord :=
  A.data.coord.sum ((tiny E.Small).sum
    (A.data.key.sum (A.data.key.prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast (w s) (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (by diag_bound s [hlen])

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 19000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  diag_bound s

private theorem tile_fast : (tiny E.Tile).Fast (w s) (s.B 21000) :=
  short ((short_sigma (fun n => E.C.records n)).trans (by diag_bound s))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 (w s) := by
  diag_bound s [E.tile_fast.len_le]

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  diag_bound s [E.C.dim]

private theorem widen : width s ≤ w s := by diag_bound s

private theorem threshold_easy :
    Bit (w s) E.coordCodec.src (s.B (10^310)) E.output.threshold := by
  exact ((A.data.threshold_easy.widen widen).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (by diag_bound s)

private theorem row_fast : E.rowCodec.Fast (w s) (budget s) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := w s) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]; diag_bound s [A.packet_fast.len_le]

private theorem key_easy {k} : A.data.key.Easy (w s) E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy (w s) E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy (w s) E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test (w s) E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits (w s) E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

private theorem post_emits :
    A.data.coord.Emits (w s) E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (by diag_bound s)

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits (w s) E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    diag_bound s [this, E.post_emits.bound_two r A.hot]
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact E.C.charge _ t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    diag_bound s [hf (E.tile r), hm r]
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  diag_bound s [A.data.coord_fast.len_le]

private theorem tax_emits :
    (tiny E.Small).Emits (w s) E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (by diag_bound s)
  · rw [← Nat.card_eq_fintype_card]; diag_bound s [E.small_card]

/-! ### Local checks -/

private theorem key_emits :
    A.data.key.Emits (w s) E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem signs_emits {σ : Type} {S : Signals σ} {f : σ → ℤ} {k n u : ℕ}
    (h : Digits (w s) S k f) (b : ∀ t, (f t).natAbs ≤ 2 ^ n)
    (space : (n + 2) * (k + 3) ≤ u) :
    bool.Emits (w s) S u (fun t => Soup.signs (f t)) := by
  have hn := (Nat.le_mul_of_pos_right _ (show 0 < k + 3 by omega)).trans space
  have hk := (Nat.le_mul_of_pos_left _ (show 0 < n + 2 by omega)).trans space
  refine .dense ?_ ?_ (by rw [Fintype.card_bool]; omega)
  · rintro (_|_)
    · exact (h.neg _ b).mono space
    · exact h.mono (by omega)
  · intro t i
    have hv := (b t).trans (Nat.pow_le_pow_right (by decide) (show n ≤ u by omega))
    cases i <;> simpa [Soup.signs] using hv

private theorem token_emits :
    ((tiny (Index s)).prod bool).Emits
      (w s) E.rowCodec.src (s.B (10^250)) E.token := by
  have hd : NDigits (w s) E.rowCodec.src 0
      (fun r => Nat.ofBits (A.word (E.key r) (E.packet r))) :=
    NDigits.ofBits_iff.mpr (A.word_easy E.key_easy E.packet_easy)
  have hb (r) : (E.difference r).natAbs ≤ 2^(tape s + 1) := by
    unfold difference
    apply (Int.natAbs_sub_le ..).trans
    rw [pow_succ, mul_two]
    apply Nat.add_le_add
    · unfold observed
      cases h : E.position (E.tile r) with
      | none => simp
      | some b =>
        cases e : E.tileBit (E.tile r) <;> simp [digit]
        exact Nat.pow_le_pow_right (by decide) b.isLt.le
    · split
      · exact (Nat.ofBits_lt_two_pow _).le
      · exact Nat.zero_le _
  have hc := (E.any_amount E.observed).sub
    (Digits.ite E.anchor_easy hd.cast (Digits.const (k := 0) 0)) _ hb
  have hw := signs_emits hc hb (u := s.B (10^250)) (by diag_bound s)
  apply (hw.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all [difference]

private theorem check_emits :
    E.localCodec.Emits (w s) E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  diag_bound s

private theorem local_emits :
    (A.data.key.prod E.localCodec).Emits (w s) E.rowCodec.src (s.B (10^260)) E.perLocal := by
  apply (E.check_emits.tag (u := E.key)
    (E.key_easy.mono (s.B_pos _))).congr
  intro r u
  unfold perLocal
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits (w s) E.rowCodec.src (s.B (10^310)) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.local_emits))).mono
    (by diag_bound s)

/-! ### Exterior charges -/

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits (w s) (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits (w s) (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by rw [← Nat.card_eq_fintype_card]; diag_bound s [hc])
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]; diag_bound s

private theorem ext_emits :
    E.coordCodec.Emits (w s) (Soup.inputCodec s).src (s.B (10^310))
      (fun p => E.output.extCharge p.1 p.2) := by
  have hd (d : E.Small) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases d with (_ | d)
    · rw [offset, Int.natAbs_neg, Int.natAbs_natCast]; diag_bound s
    · rw [offset, Int.natAbs_neg]
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (by diag_bound s)
  exact ((A.data.ext_emits.widen widen).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (by diag_bound s)

private theorem coord_length : E.coordCodec.len ≤ s.B (10^310) := by
  have small (X : Type) [Finite X] (h : Nat.card X ≤ 2 ^ s.B 20000) :
      (tiny X).len ≤ s.B 20000 := by
    rw [len_tiny]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr h
  have C : (tiny E.Color).len ≤ s.B 20000 := by
    apply small _ (E.color_card.trans _)
    have h : Nat.card E.Tile ≤ 2 ^ s.B 19000 := short_sigma (fun n => E.C.records n)
    diag_bound s [h]
  have I : (tiny (Index s)).len ≤ s.B 20000 :=
    small _ (by rw [Nat.card_fin]; diag_bound s)
  have D : (tiny E.Small).len ≤ s.B 20000 := small _ (by diag_bound s [E.small_card])
  have duo {X Y : Type} {c : Codec X} {d : Codec Y} {u v : ℕ}
      (hc : c.len ≤ u) (hd : d.len ≤ v) : (c.prod d).len ≤ u + v := by
    rw [len_prod]
    exact Nat.add_le_add hc hd
  have alt {X Y : Type} {c : Codec X} {d : Codec Y} {u v : ℕ}
      (hc : c.len ≤ u) (hd : d.len ≤ v) : (c.sum d).len ≤ (1 + u) + (1 + v) := by
    rw [len_sum]
    exact Nat.add_le_add (Nat.add_le_add_left hc _) (Nat.add_le_add_left hd _)
  have K := A.data.key_fast.len_le
  exact (alt A.data.coord_fast.len_le (alt D (alt K
    (duo K (alt (duo C C) (duo I (len_bool.le))))))).trans (by diag_bound s)

theorem listed : E.output.Listed := by
  obtain ⟨he,hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  have hr : (E.coordCodec.sum bool).Emits (w s) E.rowCodec.src (budget s) E.output.pinRow :=
    (E.charge_emits.sumElim (signs_emits he hs (u := s.B (10^310)) (by diag_bound s))).mono (by diag_bound s)
  have hh := Easy.id s.headerCodec (w := w s) (k := 0)
  have pin := signs_emits (s := s) (u := s.B (10^310)) (n := s.B (10^270)) (k := s.B (10^300)) (f := fun h : s.Header => (h.2.2.1.val : ℤ))
    (hh.snd.snd.fst.fin_val.cast.mono (Nat.zero_le _)) (fun h => by
      rw [Int.natAbs_natCast]
      exact h.2.2.1.isLt.le.trans (by diag_bound s)) (by diag_bound s)
  have hx : (E.coordCodec.sum bool).Emits (w s) s.headerCodec.src (budget s) E.output.pinExt := by
    refine ((E.ext_emits.comp (hh.fst.prod hh.snd.fst)).sumElim
      (Emits.ite (hh.fst.eq_const (fun _ => false)) pin (Emits.zero (k := 0)))).mono ?_
    rw [Nat.mul_zero, len_word, Nat.card_fin]
    diag_bound s
  obtain ⟨r⟩ := hr.pad
  obtain ⟨x⟩ := hx.pad
  exact ⟨{
    capacity := rfl
    rowFmt := E.rowCodec
    coord := E.coordCodec.sum bool
    row_fast := E.row_fast
    coord_len := by rw [len_sum, len_bool]; diag_bound s [E.coord_length]
    threshold_easy := (E.threshold_easy.sumElim (.const (k := 0) _)).mono (by diag_bound s)
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    rowEm := r
    extEm := x
  }⟩

end Stage

/-- Second cut completed. -/
theorem grouped : ∀ s, PacketCut s cutSize → ListedPhase s := by
  rintro s h A small ⟨f⟩
  obtain ⟨d,hr,he,hz⟩ := small.read_exp
  obtain ⟨E⟩ := Stage.obtain_stage h ⟨A, small, f, d, hr, he, hz⟩
  refine ⟨E.output, E.listed, fun x => ?_⟩
  rw [E.value_eq]
  exact E.uniform_quarter x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
