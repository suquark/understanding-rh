module
public import RH.Tensor.Regroup.Public
import RH.Tactics.Diagonal

/-! A sign pair records equality. For a sum of row types the input tag
selects the sparse list without enumerating either alphabet. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Codec
open Classical
set_option exponentiation.threshold 6000
variable {s : Scale}

abbrev width (s : Scale) := s.B 30000
abbrev limit (s : Scale) := s.B (10^600)
abbrev cost (s : Scale) := s.B (10^550)

namespace Sparse

variable {X Y C : Type} {a : Codec X} {b : Codec Y} {c : Codec C} {w k l : ℕ}

theorem on_sum {f : X → C → ℤ} {g : Y → C → ℤ}
    (h : c.Emits w a.src k f) (i : c.Emits w b.src l g) :
    c.Emits w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  have t := Codec.Easy.id (w:=w) (k:=0) (a.sum b)
  refine (Emits.by_cases (l:=k) (m:=l) t.isLeft.test ?_ ?_).mono (by simp)
  · refine ((h.comp ((t.pull Subtype.val).getLeft fun u => u.property)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩ _
    · rfl
    · cases h
  · have hr (u : {u : X ⊕ Y // ¬ u.isLeft}) : u.val.isRight := by
      rcases u with ⟨(x|y),h⟩
      · exact (h rfl).elim
      · rfl
    refine ((i.comp ((t.pull Subtype.val).getRight hr)).mono (by simp)).congr ?_
    rintro ⟨(x|y),h⟩ _
    · exact (h rfl).elim
    · rfl

theorem digits_sum {f : X → ℤ} {g : Y → ℤ}
    (h : Digits w a.src k f) (i : Digits w b.src l g) :
    Digits w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  intro n
  refine ((h n).sumElim (i n)).congr ?_
  rintro (x|y) <;> rfl

theorem signs {S : Signals X} {f : X → ℤ} {n u : ℕ}
    (h : Digits w S k f) (b : ∀ t, (f t).natAbs ≤ 2 ^ n)
    (space : (n + 2) * (k + 3) ≤ u) :
    bool.Emits w S u (fun t => Soup.signs (f t)) := by
  have hn := (Nat.le_mul_of_pos_right _ (show 0 < k + 3 by omega)).trans space
  have hk := (Nat.le_mul_of_pos_left _ (show 0 < n + 2 by omega)).trans space
  refine .dense ?_ ?_ (by rw [Fintype.card_bool]; omega)
  · rintro (_|_)
    · exact (h.neg _ b).mono space
    · exact h.mono (by omega)
  · intro t i
    have hv := (b t).trans (Nat.pow_le_pow_right (by decide) (show n ≤ u by omega))
    cases i <;> simpa [Soup.signs] using hv

theorem listing (B : Soup s) (r : Codec B.Row) (d : Codec B.Coord)
    (cap : B.cap = s.N * s.B (peak - gap/10))
    (fast : r.Fast (width s) (limit s)) (len : d.len ≤ cost s)
    (test : Bit (width s) d.src (cost s) B.threshold)
    (wt : Digits (width s) r.src (cost s) B.weight)
    (he : Digits (width s) r.src (cost s) B.exp)
    (hs : ∀ x, (B.exp x).natAbs ≤ 2 ^ cost s)
    (body : d.Emits (width s) r.src (cost s) B.charge)
    (ext : d.Emits (width s) (Soup.inputCodec s).src (cost s)
        (fun p => B.extCharge p.1 p.2)) : B.Listed := by
  have hr : (d.sum bool).Emits (width s) r.src (limit s) B.pinRow :=
    (body.sumElim (signs he hs (u := s.B (10^560)) (by diag_bound s))).mono (by diag_bound s)
  have hh := Easy.id s.headerCodec (w := width s) (k := 0)
  have pin := signs (u := s.B (10^560)) (n := s.B (10^270)) (k := s.B (10^300))
    (f := fun h : s.Header => (h.2.2.1.val : ℤ))
    (hh.snd.snd.fst.fin_val.cast.mono (Nat.zero_le _)) (fun h => by
      rw [Int.natAbs_natCast]
      exact h.2.2.1.isLt.le.trans (by diag_bound s)) (by diag_bound s)
  have hx : (d.sum bool).Emits (width s) s.headerCodec.src (limit s) B.pinExt := by
    refine ((ext.comp (hh.fst.prod hh.snd.fst)).sumElim
      (Emits.ite (hh.fst.eq_const (fun _ => false)) pin (Emits.zero (k := 0)))).mono ?_
    rw [Nat.mul_zero, len_word, Nat.card_fin]
    diag_bound s
  obtain ⟨a⟩ := hr.pad
  obtain ⟨b⟩ := hx.pad
  exact ⟨{
    capacity := cap
    rowFmt := r
    coord := d.sum bool
    row_fast := fast
    coord_len := by rw [len_sum, len_bool]; diag_bound s [len]
    threshold_easy := (test.sumElim (.const (k := 0) _)).mono (by diag_bound s)
    weight_easy := wt.mono (by diag_bound s)
    rowEm := a
    extEm := b
  }⟩

end Sparse

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! For each key the empty symbol counts roots. The only other local
posting is the displayed symbol, when present. Each posting uses both
signs. The alphabet itself may be much larger than the emission list. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Codec
open Classical
set_option exponentiation.threshold 6000
variable {s : Scale}
namespace Sparse

theorem short {X : Type} [Finite X] (h : Nat.card X ≤ 2^s.B 20000) :
    (tiny X).len ≤ max 4 (width s) := by
  rw [len_tiny]
  exact ((Nat.clog_le_iff_le_pow (by decide)).mpr h).trans
    ((s.B_mono (by decide : 20000 ≤ 30000)).trans (le_max_right ..))

theorem widen (s : Scale) : work s ≤ width s := s.B_mono (by decide)

abbrev mask (s : Scale) := s.B (10^520)

variable (A : Register s)
abbrev names := (tiny (Option A.Y)).prod bool

theorem labels (h : A.Valid) : Nat.card (Option A.Y) ≤ 2^s.B 20000 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_option]
  diag_bound s [h.labels]

private theorem tagged {X : Type} {S : Signals X}
    (k : X → Option A.Y) (z : X → ℤ)
    (key : (tiny (Option A.Y)).Easy (width s) S (mask s) k)
    (bits : Digits (width s) S (mask s) z)
    (small : ∀ x, (z x).natAbs ≤ 1) :
    (names A).Emits (width s) S (s.B (10^530))
      (fun x b => if b.1 = k x then Soup.signs (z x) b.2 else 0) := by
  refine ((signs bits (n := 0) (by simpa using small)
    (u:=s.B (10^530)) (by diag_bound s)).tag (key.mono (by diag_bound s))).congr ?_
  intro i x
  split_ifs <;> rfl

theorem claims (h : A.Valid) (f : A.Format) :
    (names A).Emits (width s) f.base.row.src (s.B (10^540)) A.announce := by
  let u (x : Option A.Y) : ℤ := if x.isSome then 1 else 0
  have tag := f.tag_easy.widen (widen s)
  have len : (tiny (Option A.Y)).len ≤ width s :=
    ((show (tiny (Option A.Y)).len ≤ s.B 20000 by
      rw [len_tiny]; exact (Nat.clog_le_iff_le_pow (by decide)).mpr (labels A h))).trans (widen s)
  have low : Digits (width s) f.base.row.src (mask s) (fun x => u (A.tag x)) :=
    (tag.gate_digits (short (labels A h)) u).mono (by diag_bound s [len])
  have root : Digits (width s) f.base.row.src (mask s) (fun x => (A.root x).toNat) :=
    fun j => ((f.root_easy.widen (widen s)).map
      (fun i => (i.toNat:ℤ).testBit j)).mono (by diag_bound s)
  have r := tagged A (fun _ => none) _ (.const _) root (by intro x; cases A.root x <;> decide)
  have l := tagged A A.tag _ (tag.mono (by diag_bound s)) low
    (by intro x; unfold u; split <;> decide)
  refine ((r.add l).mono (by diag_bound s)).congr ?_
  rintro x ⟨(_|y),b⟩
  · cases e : A.tag x <;> simp [announce,claim,u,Soup.signs]
  · by_cases e : A.tag x = some y
    · simp [announce,claim,e,u]
    · simp [announce,claim,e,Ne.symm e,Soup.signs]

variable {D : Type} (V : Kit 1 D) (g : V.R → Multiset A.Y)

private theorem label_of (r : V.R) (one : (g r).card ≤ 1) :
    ∃ d : Option A.Y, ∀ y : A.Y, (g r).count y = if d = some y then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp one with h|h
  · exact ⟨none,by simp [Multiset.card_eq_zero.mp h]⟩
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp h
  refine ⟨some a,fun y => ?_⟩
  rw [ha,Multiset.count_singleton]
  simp only [Option.some.injEq,eq_comm]

theorem given_emits (one : ∀ r, (g r).card ≤ 1) (records : Nat.card V.R ≤ 2^s.B 10100) :
    (names A).Emits (width s) (tiny V.R).src (s.B (10^540)) (A.confirm V g) := by
  choose y hy using fun r => label_of A V g r (one r)
  let u (r : V.R) : ℤ := if (y r).isSome then -1 else 0
  let t (r : V.R) : ℤ := if V.terminal r = some 0 then -1 else 0
  have hs := short (s:=s) (records.trans (by diag_bound s))
  have self := Easy.id (w:=width s) (k:=0) (tiny V.R)
  have easy (a : V.R → ℤ) : Digits (width s) (tiny V.R).src (mask s) a :=
    (self.gate_digits hs a).mono (by rw [Nat.mul_zero]; diag_bound s)
  have r := tagged A (fun _ => none) _ (.const _) (easy t)
    (by intro x; unfold t; split <;> decide)
  have l := tagged A y _ ((self.gate_easy hs y).mono (by rw [Nat.mul_zero]; diag_bound s))
    (easy u) (by intro x; unfold u; split <;> decide)
  refine ((r.add l).mono (by diag_bound s)).congr ?_
  rintro x ⟨(_|a),b⟩
  · cases e : y x <;> simp [confirm,given,e,t,u,Soup.signs] <;> split_ifs <;> simp
  · by_cases e : y x = some a
    · simp [confirm,given,hy,e,u]
    · simp [confirm,given,hy,e,Ne.symm e,Soup.signs]

end Sparse

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! The row type is the disjoint union of the original public rows and
the pair consisting of a public key and a short private row. A global
charge vector has few coordinates, while socket charges are sparse. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Codec
open Classical
set_option exponentiation.threshold 6000
variable {s : Scale}
namespace Sparse
variable {D : Type} [Finite D] (A : Register s) (f : A.Format)
    (G : CostGate D) (V : Kit 1 D) (g : V.R → Multiset A.Y)

abbrev privateRow := f.base.key.prod (tiny V.R)
abbrev rowCodec := f.base.row.sum (privateRow A f V)
abbrev localCodec := ((tiny (Color V)).prod (tiny (Color V))).sum (names A)
abbrev coordCodec := f.base.coord.sum
  ((tiny D).sum ((tiny Unit).sum (f.base.key.prod (localCodec A V))))

abbrev step (s : Scale) := s.B (10^545)
variable (gate : GateOK G s.D) (dim : Nat.card D ≤ s.B 2)
    (records : Nat.card V.R ≤ 2^s.B 10100)
    (price : ∀ r d, |V.charge r d| ≤ (2:ℤ)^s.B 201)

omit [Finite D] in
include records in
theorem amount (v : V.R → ℤ) :
    Digits (width s) (privateRow A f V).src 1 (fun p => v p.2) := by
  have h := short (s:=s) (records.trans (by diag_bound s))
  simpa only [Nat.mul_zero,Nat.zero_add,id_eq] using
    ((Easy.id (w:=width s) (k:=0) (privateRow A f V)).snd.gate_digits h v)

omit [Finite D] in
include price in
theorem amount_bound (r : V.R) (d : D) : (V.charge r d).natAbs ≤ 2^s.B 201 := by
  rw [← Int.ofNat_le,Int.natCast_natAbs,Int.natCast_pow]
  exact price r d

include gate dim in
theorem left (h : A.Valid) :
    (coordCodec A f V).Emits (width s) f.base.row.src (step s) (A.leftCharge G V) := by
  have mult (r : A.data.Row) (d : D) : (G.slope d * A.data.exp r).natAbs ≤ 2 ^ fuel s := by
    have b : (G.slope d).natAbs ≤ 1 := by simpa [← Int.ofNat_le] using gate.slope d
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul b (f.exp_bound r)).trans_eq (one_mul _)
  have tax : (tiny D).Emits (width s) f.base.row.src (mask s)
      (fun r d => G.slope d * A.data.exp r) := by
    let := Fintype.ofFinite D
    refine .dense (fun d => ?_) (fun r d => (mult r d).trans (by diag_bound s)) ?_
    · exact ((Digits.const (k:=0) (G.slope d)).mul
        (f.exp_easy.widen (widen s)) _ (fun r => mult r d)).mono (by diag_bound s)
    · rw [← Nat.card_eq_fintype_card]
      diag_bound s [dim]
  have loc : (localCodec A V).Emits (width s) f.base.row.src (s.B (10^541)) (A.leftLocal V) :=
    ((Emits.zero (k:=0)).sumElim (claims A h f)).mono (by diag_bound s)
  have key := loc.tag ((f.base.key_easy.widen (widen s)).mono
    (by diag_bound s : fuel s ≤ s.B (10^541)))
  exact ((f.base.charge_emits.widen (widen s)).sumElim (tax.sumElim
    ((Emits.zero (k:=0)).sumElim key))).mono (by diag_bound s)

include records price dim in
theorem right (one : ∀ r, (g r).card ≤ 1) :
    (coordCodec A f V).Emits (width s) (privateRow A f V).src (step s) (A.rightCharge V g) := by
  let c := privateRow A f V
  have me := Easy.id (w:=width s) (k:=0) c
  have hs := short (s:=s) (records.trans (by diag_bound s))
  have sockets : ((tiny (Color V)).prod (tiny (Color V))).Emits
      (width s) c.src (4*(1+1)) (socketCharge (socket V ∘ Prod.snd)) := by
    exact emits_socketCharge (fun i => by
      simpa only [Nat.mul_zero,Nat.zero_add,id_eq,Function.comp_apply] using
        (me.snd.gate_easy (d:=(tiny (Color V)).prod (tiny (Color V))) hs (socket V · i))) le_rfl
  have loc : (localCodec A V).Emits (width s) c.src (s.B (10^541))
      (fun p => A.rightLocal V g p.2) :=
    (sockets.sumElim ((given_emits A V g one records).comp me.snd)).mono
      (by rw [Nat.mul_zero]; diag_bound s)
  have key := loc.tag (me.fst.mono (Nat.zero_le _))
  have tax : (tiny D).Emits (width s) c.src (mask s) (fun p => V.charge p.2) := by
    let := Fintype.ofFinite D
    refine .dense (fun d => (amount A f V records (V.charge · d)).mono (s.B_pos _))
      (fun p d => (amount_bound V price p.2 d).trans (by diag_bound s)) ?_
    rw [← Nat.card_eq_fintype_card]
    diag_bound s [dim]
  have bad : (tiny Unit).Emits (width s) c.src 1 (fun p _ => fault V p.2) := by
    refine .dense (fun _ => amount A f V records (fault V)) ?_ (by simp)
    intro p i
    unfold fault
    split <;> decide
  exact ((Emits.zero (k:=0)).sumElim (tax.sumElim
    (bad.sumElim key))).mono (by diag_bound s)

include gate dim in
theorem exterior :
    (coordCodec A f V).Emits (width s) (Soup.inputCodec s).src (cost s)
      (fun p => (A.output G V g).extCharge p.1 p.2) := by
  have fixed : (tiny D).Emits (width s) (Soup.inputCodec s).src (mask s)
      (fun _ d => -G.limit d) := by
    let := Fintype.ofFinite D
    refine .dense (fun _ => .const _) ?_ ?_
    · intro p d
      have h : (G.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le,Int.natCast_natAbs]
        exact gate.limit d
      rw [Int.natAbs_neg]
      exact h.trans (by diag_bound s)
    · rw [← Nat.card_eq_fintype_card]
      diag_bound s [dim]
  have at0 : (tiny D).Emits (width s) (Soup.inputCodec s).src (step s)
      (fun p => atZero s (fun d => -G.limit d) p.1) := by
    refine (Emits.ite ((Easy.id (k:=0) _).fst.eq_const _) fixed (Emits.zero (k:=0))).mono ?_
    rw [len_word,Nat.card_fin]
    diag_bound s
  exact ((f.base.ext_emits.widen (widen s)).sumElim
    (at0.sumElim (Emits.zero (k:=0)))).mono (by diag_bound s)

end Sparse

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end

/-! The wire format contains the key once. Each private row is short
enough to derive its weight and each coordinate of its fee in one step.
The two input alternatives and the exterior pins use the same code. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
open Codec
open Classical
set_option exponentiation.threshold 6000
variable {s : Scale}

open Sparse
variable (A : Register s) (h : A.Valid) (f : A.Format)
    {D : Type} [Finite D] (G : CostGate D) (V : Kit 1 D) (g : V.R → Multiset A.Y)

omit [Finite D] in
private theorem row_fast (records : Nat.card V.R ≤ 2^s.B 10100) :
    (rowCodec A f V).Fast (width s) (limit s) := by
  have t : (tiny V.R).Fast (width s) (fuel s) := by
    have k := (Nat.clog_le_iff_le_pow (by decide)).mpr records
    exact (fast_tiny _).mono (by diag_bound s [k])
  exact ((f.base.row_fast.widen (widen s)).sum
    ((f.base.key_fast.widen (widen s)).prod t)).mono (by diag_bound s)

include h in
private theorem coord_length (dim : Nat.card D ≤ s.B 2) (records : Nat.card V.R ≤ 2^s.B 10100) :
    (coordCodec A f V).len ≤ cost s := by
  have tiny_len {X : Type} [Finite X] (hx : Nat.card X ≤ 2^s.B 20000) :
      (tiny X).len ≤ s.B 20000 := by
    rw [len_tiny]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hx
  have c := tiny_len ((color_card V).trans (by diag_bound s [records]))
  have i := tiny_len (labels A h)
  have d : (tiny D).len ≤ s.B 20000 := tiny_len (by diag_bound s [dim])
  have u : (tiny Unit).len ≤ s.B 20000 := tiny_len (by simp; exact Nat.one_le_pow _ _ (by decide))
  have prod {X Y : Type} {a : Codec X} {b : Codec Y} {j k : ℕ}
      (ha : a.len ≤ j) (hb : b.len ≤ k) : (a.prod b).len ≤ j+k := by
    rw [len_prod]
    exact Nat.add_le_add ha hb
  have alt {X Y : Type} {a : Codec X} {b : Codec Y} {j k : ℕ}
      (ha : a.len ≤ j) (hb : b.len ≤ k) : (a.sum b).len ≤ (1+j)+(1+k) := by
    rw [len_sum]
    exact Nat.add_le_add (Nat.add_le_add_left ha _) (Nat.add_le_add_left hb _)
  exact (alt f.base.coord_fast.len_le (alt d (alt u
    (prod f.base.key_fast.len_le (alt (prod c c) (prod i len_bool.le)))))).trans
      (by diag_bound s)

include h f in
theorem listed (one : ∀ r, (g r).card ≤ 1) (gate : GateOK G s.D)
    (dim : Nat.card D ≤ s.B 2) (records : Nat.card V.R ≤ 2^s.B 10100)
    (price : ∀ r d, |V.charge r d| ≤ (2:ℤ)^s.B 201) :
    (A.output G V g).Listed := by
  refine Sparse.listing (A.output G V g) (rowCodec A f V) (coordCodec A f V) rfl
    (row_fast A f V records) (coord_length A h f V dim records) ?_ ?_ ?_ ?_ ?_
    (exterior A f G V g gate dim)
  · exact ((f.base.threshold_easy.widen (widen s)).sumElim
      (.const (k:=0) _)).mono (by diag_bound s)
  · exact (digits_sum (Digits.const (k:=0) 1) (amount A f V records V.wt)).mono
      (by diag_bound s)
  · exact (digits_sum (f.exp_easy.widen (widen s)) (amount A f V records (V.charge · G.τ))).mono
      (by diag_bound s)
  · rintro (r|r)
    · exact (f.exp_bound r).trans (by diag_bound s)
    · exact (amount_bound V price r.2 G.τ).trans (by diag_bound s)
  · exact (on_sum (Sparse.left A f G V gate dim h)
      (Sparse.right A f V g dim records price one)).mono (by diag_bound s)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Register
end
end
