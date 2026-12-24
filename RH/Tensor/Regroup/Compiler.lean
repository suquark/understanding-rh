module
public import RH.Tensor.Regroup.Register
public import RH.Tensor.Regroup.RankFee
public import RH.Tensor.Regroup.Costs
import RH.Tactics.Diagonal
public import RH.Tensor.Regroup.Assembly

/-! Code the public register before adding the private columns.
The second row type records one station and its predecessor. It uses
the central key of its part and carries no tile, root or exponent. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
open Params
open scoped Classical
set_option exponentiation.threshold 6000
set_option synthInstance.maxSize 2048

variable {s : Scale} {B : RingHost.Bus s}

namespace PublicRows
open Codec Register.Sparse
open Register (work fuel)

abbrev rowCodec (B : RingHost.Bus s) : Codec (Row B) :=
  (Display.codec B).sum (Display.rankRowCodec s)

abbrev keyPair (s : Scale) := (Display.keyCodec s).sum (Display.keyCodec s)

abbrev coordCodec (B : RingHost.Bus s) : Codec (Coord B) :=
  (keyPair s).sum ((Display.rankCodec s).sum ((PublicHead.codec s).sum
    ((Edges.codec B).sum ((tiny Unit).sum (tiny Unit)))))

private theorem easySum {α β γ : Type} {a : Codec α} {b : Codec β} {d : Codec γ}
    {f : α → γ} {g : β → γ} {w k l : ℕ}
    (h : d.Easy w a.src k f) (i : d.Easy w b.src l g) :
    d.Easy w (a.sum b).src (k+l+1) (Sum.elim f g) := by
  intro n
  refine ((h n).sumElim (i n)).congr ?_
  rintro (x|y) <;> rfl

theorem public_row_fast (c : Code B) : (rowCodec B).Fast (work s) (fuel s) := by
  have k := PublicLabels.Sized.key_fast s
  exact ((Display.fast c).sum (PublicLabels.Sized.row_fast k)).mono (by diag_bound s)

theorem public_coord_fast (c : Code B) : (coordCodec B).Fast (work s) (fuel s) := by
  have k := Display.key_fast s
  have b := PublicLabels.Sized.bill_fast (PublicLabels.Sized.key_fast s)
  have u : (tiny Unit).Fast (work s) 9 := by simpa using fast_tiny (w:=work s) Unit
  exact ((k.sum k).sum (b.sum ((PublicHead.fast_codec s).sum
    ((Edges.coord_fast c).sum (u.sum u))))).mono (by diag_bound s)

theorem public_threshold (B : RingHost.Bus s) : Bit (work s) (coordCodec B).src (fuel s) (threshold B) := by
  have first : Bit (work s) (keyPair s).src 0 limit :=
    (Easy.id _).isLeft.congr (by rintro (x|y) <;> rfl)
  have ranks := PublicLabels.threshold_bit (PublicLabels.Sized.key s) s (work s)
  exact (first.sumElim (ranks.sumElim (.const (k:=0) false))).mono (by diag_bound s)

theorem public_key (c : Code B) : (Display.keyCodec s).Easy (work s) (rowCodec B).src 2 key :=
  easySum (Display.key_easy c) (Display.row_key_easy s)

theorem public_root (c : Code B) : Bit (work s) (rowCodec B).src 2 root :=
  (Display.root_easy c).sumElim (.const (k:=0) false)

theorem public_tag (c : Code B) : (tiny (Option (Label B))).Easy (work s) (rowCodec B).src 2 tag :=
  easySum (Display.letter_gate c (fun a => some (some a))) (.const (k:=0) none)

theorem public_exp (c : Code B) : Digits (work s) (rowCodec B).src (fuel s) exponent :=
  (digits_sum (Display.shift_fast c) (.const (k:=0) 0)).mono (by diag_bound s)

theorem public_exp_bound (r : Row B) : (exponent r).natAbs ≤ 2^fuel s := by
  cases r with
  | inl u => exact (PublicHead.amount_bound Display.head u).trans (by diag_bound s)
  | inr _ => exact Nat.zero_le _

/-! Each public row pays for its own key twice, once for the root count
and once for coverage. Only display rows pay for cut edges and occupy a
position in the display budget. The exterior allowance is per input
address, even though the headers refer to all N * L stations. -/

private theorem load_bound {n k : ℕ} (h : n ≤ 2^k) (b : Bool) :
    (load n b).natAbs ≤ 2^k := by
  have h1 : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
  cases b <;> simp only [load, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem size_bits (s : Scale) : size s ≤ 2^(s.B (10^499)) := by
  unfold size terminals
  diag_bound s

theorem ticket_emits (c : Code B) :
    (keyPair s).Emits (work s) (rowCodec B).src (s.B (10^499) + s.B (10^499))
      (ticket key root (size s)) := by
  have h := public_root c
  have a : Digits (work s) (rowCodec B).src (s.B (10^499))
      (fun r => ((root r).toNat:ℤ)) :=
    fun j => (h.map (fun b => (b.toNat:ℤ).testBit j)).mono (by diag_bound s)
  have b : Digits (work s) (rowCodec B).src (s.B (10^499))
      (fun r => load (size s) (root r)) :=
    fun j => (h.map (fun b => (load (size s) b).testBit j)).mono (by diag_bound s)
  have t := (public_key c).mono (show 2 ≤ s.B (10^499) by diag_bound s)
  have l := Emits.single t a (fun r => by
    cases root r <;> simp only [Bool.toNat_false, Bool.toNat_true, Int.natAbs_natCast]
    · exact Nat.zero_le _
    · exact Nat.one_le_two_pow) (s.B_pos _)
  have m := Emits.single t b (fun r => load_bound (size_bits s) _) (s.B_pos _)
  exact l.sumElim m

theorem public_charge (c : Code B) :
    (coordCodec B).Emits (work s) (rowCodec B).src (fuel s) charge := by
  have grant := PublicLabels.Sized.row_emits s (PublicLabels.Sized.key s) (Display.cap_bits s)
  have rk := on_sum (Display.rankFee_emits c) grant
  have hd := on_sum (b:=Display.rankRowCodec s) (Display.charges_fast c) (Emits.zero (k:=0))
  have cut := on_sum (b:=Display.rankRowCodec s) (Edges.charge_emits c) (Emits.zero (k:=0))
  have er := on_sum (b:=Display.rankRowCodec s) (PublicLabels.fault_emits (Display.printed_test c))
    (Emits.zero (k:=0))
  have unit : (tiny Unit).Emits (work s) (Display.codec B).src 1 (fun _ _ => (1:ℤ)) :=
    .dense (fun _ => .const 1) (fun _ _ => Nat.one_le_two_pow) (by simp)
  have count := on_sum (b:=Display.rankRowCodec s) unit (Emits.zero (k:=0))
  exact ((ticket_emits c).sumElim
    (rk.sumElim (hd.sumElim (cut.sumElim (er.sumElim count))))).mono (by diag_bound s)

theorem public_exterior (B : RingHost.Bus s) :
    (coordCodec B).Emits (work s) (Soup.inputCodec s).src (fuel s)
      (fun x => exterior x.1 x.2) := by
  have z : (tiny Unit).Emits (work s) (Soup.inputCodec s).src (s.B (10^499))
      (fun _ _ => -(s.B posts:ℤ)) := by
    refine .dense (fun _ => .const _) (fun _ _ => ?_) (by rw [Fintype.card_unit]; exact s.B_pos _)
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    diag_bound s
  have hd := PublicHead.external_fast (w:=work s) s
  exact ((Emits.zero (c:=keyPair s) (k:=0)).sumElim
    ((Emits.zero (c:=Display.rankCodec s) (k:=0)).sumElim
      (hd.sumElim ((Emits.zero (c:=Edges.codec B) (k:=0)).sumElim
        ((Emits.zero (c:=tiny Unit) (k:=0)).sumElim z))))).mono (by diag_bound s)

def fast (c : Code B) : (register B).Format where
  base := {
    row := rowCodec B
    key := Display.keyCodec s
    coord := coordCodec B
    row_fast := public_row_fast c
    key_fast := (Display.key_fast s).mono (by diag_bound s)
    coord_fast := public_coord_fast c
    key_easy := (public_key c).mono (by diag_bound s)
    threshold_easy := public_threshold B
    weight_easy := .const 1
    charge_emits := public_charge c
    ext_emits := public_exterior B
  }
  root_easy := (public_root c).mono (by diag_bound s)
  tag_easy := (public_tag c).mono (by diag_bound s)
  exp_easy := public_exp c
  exp_bound := public_exp_bound

end PublicRows

/-! One public proposal represents exactly one admissible list of displays.
Each grant has weight one, shift zero and no displayed letter. -/

theorem PublicRows.valid (c : Code B) : (PublicRows.register B).Valid := by
  refine Register.valid_of_format _ (PublicRows.fast c) (label_count c) (fun _ => rfl)
    PublicRows.complete le_rfl ?_ (PublicRows.one B) (PublicRows.short B)
  rintro (u|a) r
  · exact Option.some_ne_none _
  · cases r

def compilePublic (c : Code B) : PublicCompiler B where
  A := PublicRows.register B
  valid := PublicRows.valid c
  fast := PublicRows.fast c
  letters := Equiv.refl _
  rows := PublicRows.rows B
  keys := PublicRows.keys B
  check x e := PublicRows.check B e x
  shift e := PublicRows.shift_eq e.val
  shown e k := by
    change _ = (showAt (PublicRows.shown e.val) k.val).map id
    rw [Multiset.map_id]
    exact PublicRows.display_eq k.val e.val

/-! Use the same bounded code for the private tiles and for the public
compiler. After this step the only geometric input is Regroup. -/

variable {m q : ℕ}

def joinOfRegroup (U : Kit (RingHost.arity s) (axes Unit q)) (hq : q ≤ s.T)
    (e : Code (bus m s q U)) (charge : ∀ r d, |U.charge r d| ≤ (2:ℤ)^s.B 200)
    (cap : ∀ x (u : (bus m s q U).Deal x), (bus m s q U).Accepted u →
      ∑ i, (u.2 i).rows.card ≤ capacity m last s q) (h : Regroup e) :
    Join s m q U :=
  PublicCompiler.finish U hq e (compilePublic e) charge cap h

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch
end
end
