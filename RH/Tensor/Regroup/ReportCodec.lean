module
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Regroup.CostBounds
public import RH.Tensor.Regroup.StationCodes
import RH.Tactics.Diagonal

/-! The row has a short local letter and separately addressable site
names. Only the letter and a local dart enter any single lookup. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open Codec Separator Register
open scoped Classical
set_option exponentiation.threshold 6000

abbrev track (s : Scale) : Codec (Track s) := Codec.pi fun _ : Times s => RingHost.siteCodec s
abbrev codec {s : Scale} (B : RingHost.Bus s) : Codec (Display B) :=
  (tiny (Letter B)).prod ((fin (cap s+1)).prod ((track s).prod
    ((Codec.pi (fun _ : Port => track s)).prod
      ((Codec.pi (fun _ : Port => tiny (Dart B.kit.R))).prod (bool.prod s.pinCodec)))))

variable {s : Scale} {B : RingHost.Bus s} (c : Code B)

theorem track_fast (s : Scale) : (track s).Fast (work s) (s.B (10^9)) := by
  exact (Fast.pi (fun _ : Times s => PublicLabels.Sized.station_fast s)).mono (by
    rw [Nat.card_fin]
    diag_bound s [RankSep.rounds_small s])

include c

theorem letter_len : (tiny (Letter B)).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide), Nat.card_eq_fintype_card]
  have a := label_count c
  rw [Fintype.card_option] at a
  exact Nat.le_of_succ_le a

theorem peer_len : (tiny (Dart B.kit.R)).len ≤ s.B 120 := by
  have r : Nat.card B.kit.R ≤ 2^s.B 115 := by
    simpa [pad] using Nat.card_le_card_of_injective c c.injective
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide), Nat.card_prod,Nat.card_fin]
  diag_bound s [r]

theorem local_len :
    ((tiny (Letter B)).prod (tiny (Dart B.kit.R))).len ≤ max 4 (work s) := by
  rw [len_prod]
  exact (Nat.add_le_add (letter_len c) (peer_len c)).trans
    ((show s.B 200 + s.B 120 ≤ work s by diag_bound s).trans (le_max_right 4 _))

theorem fast : (codec B).Fast (work s) (s.B (10^40)) := by
  have k : Nat.clog 2 (cap s+1) ≤ s.B 3 := PublicLabels.Sized.length s
  have t := track_fast s
  have e := letter_len c
  have u := peer_len c
  rw [len_tiny] at e u
  exact ((fast_tiny _).prod ((fast_fin _).prod (t.prod
    ((Fast.pi (fun _ : Port => t)).prod
      ((Fast.pi (fun _ : Port => fast_tiny _)).prod (fast_bool.prod s.fast_pinCodec)))))).mono
    (by rw [Nat.card_fin]; diag_bound s [e,u,k])

theorem letter_gate {α : Type} {a : Codec α} (f : Letter B → α) :
    a.Easy (work s) (codec B).src 1 (fun u => f u.letter) := by
  have h := (Easy.id (w:=work s) (k:=0) (codec B)).fst
  have z := (letter_len c).trans ((show s.B 200 ≤ work s by diag_bound s).trans (le_max_right 4 _))
  simpa only [Nat.mul_zero,Nat.zero_add] using! h.gate_easy (d:=a) z f

theorem letter_test (P : Letter B → Prop) :
    Test (work s) (codec B).src 1 (fun u => P u.letter) :=
  easy_bool_iff.mp (letter_gate (a:=bool) c (fun a => decide (P a)))

theorem part_easy :
    (PublicLabels.Sized.key s).Easy (work s) (codec B).src 1 (part (B:=B)) := by
  have h := Easy.id (w:=work s) (k:=1) (codec B)
  exact (h.snd.snd.fst.apply (Fin.last (count s))).prod
    (letter_gate c fun a => (finProdFinEquiv.symm
      ((RankSep.history (rate s) a.row.current).1 (Fin.last (count s)))).2)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end

/-! The terminal and its bit are read from the local letter. The
station name is copied, and a marked letter also copies the full pin. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open Codec Register
open scoped Classical
set_option exponentiation.threshold 6000

variable {s : Scale} {B : RingHost.Bus s} (c : Code B)
include c

theorem head_easy :
    (RingHost.headerCodec s).option.Easy (work s) (codec B).src (s.B (10^498)) (head (B:=B)) := by
  have h := Easy.id (w:=work s) (k:=0) (codec B)
  have val := (h.snd.snd.fst.apply 0).prod h.snd.snd.snd.snd.snd
  exact (Easy.ite (letter_test c fun a => B.marked a.row.tile = true) val.some
    (.const (k:=0) none)).mono (by diag_bound s)

theorem need_easy :
    (PublicHead.needCodec s).option.Easy (work s) (codec B).src (s.B (10^498)) (need (B:=B)) := by
  have h := Easy.id (w:=work s) (k:=1) (codec B)
  let f (a : Letter B) := PublicHead.slot (B.kit.terminal a.row.tile)
  have slot := letter_gate (a:=(fin (RingHost.headerLen s)).prod bool) c (fun a =>
    ((f a).getD (PublicHead.zero s), B.kit.bit a.row.tile))
  refine ((Easy.ite (letter_test c fun a => (f a).isSome = true)
    ((h.snd.snd.fst.apply 0).prod slot).some (.const (k:=0) none)).mono
    (by diag_bound s)).congr ?_
  intro u
  change (if (f u.letter).isSome then some (u.site, (f u.letter).getD (PublicHead.zero s),
    B.kit.bit u.row.tile) else none) =
      (f u.letter).map fun j => (u.site,j,B.kit.bit u.row.tile)
  cases f u.letter <;> rfl

theorem charges_fast :
    (PublicHead.codec s).Emits (work s) (codec B).src (s.B (10^499))
      (PublicHead.row (head (B:=B)) need) :=
  PublicHead.row_fast (head_easy c) (need_easy c)

theorem shift_fast :
    Digits (work s) (codec B).src (s.B (10^499)) (PublicHead.amount (head (B:=B))) :=
  PublicHead.amount_fast (head_easy c)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end

/-! A used dart either stays inside a station or crosses one of its
three cables. On a cable the two recorded slots must already agree
under port and bit reversal. Compare the far site with the named neighbour. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open Codec Register
open scoped Classical
set_option exponentiation.threshold 6000

variable {s : Scale} {B : RingHost.Bus s} (c : Code B)
include c

theorem physical_test (i : Port) :
    Test (work s) (codec B).src (s.B (10^20))
      (fun u => Physical (B:=B) u.site (u.row.tile,i) (u.other i 0) (u.peer i)) := by
  have h := Easy.id (w:=work s) (k:=0) (codec B)
  have p := h.snd.snd.fst.apply 0
  have q := (h.snd.snd.snd.fst.apply i).apply 0
  have pair := h.fst.prod (h.snd.snd.snd.snd.fst.apply i)
  have localTest (P : Letter B × Dart B.kit.R → Prop) :
      Test (work s) (codec B).src 1 (fun u => P (u.letter,u.peer i)) := by
    simpa only [Nat.mul_zero,Nat.zero_add] using! pair.gate_test (local_len c) P
  have inside := localTest fun a => B.Internal (a.1.row.tile,i) a.2
  have across (j : RingHost.Dir) := (localTest fun a => B.Bridge (a.1.row.tile,i) a.2 j).and
    (q.eq ((RingHost.near_easy s j).comp p))
  exact ((inside.and (q.eq p)).or (Test.ex across)).mono (by
    rw [Nat.card_fin, Nat.mul_zero, RingHost.siteCodec, len_prod, s.pid_len, len_fin]
    diag_bound s [RingHost.slot_len s])

theorem different_test (i : Port) :
    Test (work s) (codec B).src (s.B (10^201))
      (fun u => (u.there i).2.1 (Fin.last (count s)) ≠ u.part) := by
  have h := Easy.id (w:=work s) (k:=1) (codec B)
  have p : (PublicLabels.Sized.key s).Easy (work s) (codec B).src 1
      (fun u => (u.there i).2.1 (Fin.last (count s))) :=
    ((h.snd.snd.snd.fst.apply i).apply (Fin.last (count s))).prod (letter_gate c
      (fun a => (finProdFinEquiv.symm ((a.row.incoming i).1 (Fin.last (count s)))).2))
  exact (p.eq (part_easy c)).not.mono (by diag_bound s [(PublicLabels.Sized.key_fast s).len_le])

theorem printed_test : Test (work s) (codec B).src (s.B (10^499)) (Printed (B:=B)) := by
  have h := Easy.id (w:=work s) (k:=0) (codec B)
  have shown := letter_test c fun a =>
    Sum.elim (fun _ => false) (fun _ => true) a = true ∨ a.row.visible
  have blank := (letter_test c fun a => B.marked a.row.tile ≠ true).imp
    ((h.snd.snd.snd.snd.snd.fst.eq_const false).and
      (h.snd.snd.snd.snd.snd.snd.eq_const (0,false)))
  have unused (i : Port) : Test (work s) (codec B).src (s.B (10^40))
      (fun u => ¬u.row.crosses i → u.other i = u.own ∧ u.peer i = (u.row.tile,i)) := by
    have t : (track s).Easy (work s) (codec B).src 0 (fun u => u.other i) :=
      h.snd.snd.snd.fst.apply i
    have j : (tiny (Dart B.kit.R)).Easy (work s) (codec B).src 0 (fun u => u.peer i) :=
      h.snd.snd.snd.snd.fst.apply i
    exact ((letter_test c fun a => ¬a.row.crosses i).imp
      ((t.eq h.snd.snd.fst).and (j.eq (letter_gate c fun a => (a.row.tile,i))))).mono
        (by diag_bound s [(track_fast s).len_le,peer_len c])
  have used (i : Port) := (letter_test c fun a => a.row.crosses i).imp
    ((physical_test c i).and (different_test c i))
  refine ((shown.and (blank.and ((Test.all unused).and (Test.all used)))).mono ?_).congr ?_
  · rw [Nat.card_fin, len_bool, Scale.pinCodec, len_prod, len_fin, len_bool]
    diag_bound s [s.pin_index_len]
  · exact fun _ => ⟨fun ⟨a,b,d,e⟩ => ⟨a,b,d,e⟩,
      fun ok => ⟨ok.shown,ok.blank,ok.unused,ok.used⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end
