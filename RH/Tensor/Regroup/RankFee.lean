module
public import RH.Tensor.Regroup.ReportCodec
public import RH.Tensor.Regroup.LabelCost
public import RH.Tensor.Regroup.StationCodes
import RH.Tactics.Diagonal

/-! Emitting all station charges from a display. The track names come from
the explicit public words. Local ranks, the small table and the two key
flags depend on the letter alone. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open PublicLabels Codec Register Separator
open scoped Classical
set_option exponentiation.threshold 6000

variable {s : Scale} {B : RingHost.Bus s} (c : Code B)

abbrev askCodec (s : Scale) : Codec (Ask s) := requestCode (Sized.key s) s
abbrev rankCodec (s : Scale) := billCode (Sized.key s) s
abbrev rankRowCodec (s : Scale) := rowCode (Sized.key s) s

theorem key_fast (s : Scale) : (keyCodec s).Fast (work s) (s.B (10^400)) := by
  have v : Nat.clog 2 (Nat.card (Option (Fin (localSize s)))) ≤ s.B 121 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin,
      Nat.clog_le_iff_le_pow (by decide)]
    refine (Nat.add_le_add_right (show localSize s ≤ 2^s.B 120 from RankSep.padded_names s) 1).trans ?_
    diag_bound s
  exact ((Sized.key_fast s).prod (fast_tiny _)).mono (by diag_bound s [v])

theorem row_key_easy (s : Scale) :
    (keyCodec s).Easy (work s) (rankRowCodec s).src 0 (fun x => (rowKey x,none)) :=
  (Easy.id _).fst.fst.prod (.const none)

include c

theorem key_easy : (keyCodec s).Easy (work s) (codec B).src 1 key := by
  let aux (a : Letter B) : Option (Fin (localSize s)) :=
    if (Sum.elim (fun _ => false) (fun _ => true) a) ∧ a.row.root = none
    then some a.row.name else none
  exact (part_easy c).prod (letter_gate c aux)

theorem root_easy : Bit (work s) (codec B).src 1 root :=
  easy_bool_iff.mp (letter_gate (a:=bool) c fun a =>
    (Sum.elim (fun _ => false) (fun _ => true) a) || a.row.root.isSome)

private theorem site_easy {p : Display B → RingHost.Site s}
    (h : (RingHost.siteCodec s).Easy (work s) (codec B).src 1 p)
    (f : Letter B → Fin (localSize s)) :
    (siteCode (Sized.key s) s).Easy (work s) (codec B).src 1
      (fun u => u.claim (p u) (f u.letter)) := by
  have t := Easy.id (w:=work s) (k:=1) (codec B)
  exact (part_easy c).prod (t.snd.fst.prod ((letter_gate c fun a =>
    (finProdFinEquiv.symm (f a)).1).prod h))

theorem station_easy :
    (askCodec s).Easy (work s) (codec B).src 1
      (fun u => Sum.inr (u.claim u.site u.row.name,u.row.file)) := by
  have t := Easy.id (w:=work s) (k:=1) (codec B)
  exact ((site_easy c (t.snd.snd.fst.apply 0) (fun a => a.row.name)).prod
    (letter_gate c fun a => a.row.file)).inr

theorem own_easy (j : Times s) :
    (askCodec s).Easy (work s) (codec B).src 1
      (fun u => Sum.inl (u.claim (u.own j) (u.selfPath.1 j))) := by
  have t := Easy.id (w:=work s) (k:=1) (codec B)
  exact (site_easy c (t.snd.snd.fst.apply j)
    (fun a => (RankSep.history (rate s) a.row.current).1 j)).inl

theorem peer_easy (t : Port × Times s) :
    (askCodec s).Easy (work s) (codec B).src 1
      (fun u => Sum.inl (u.claim (u.other t.1 t.2) ((u.row.incoming t.1).1 t.2))) := by
  have raw := Easy.id (w:=work s) (k:=1) (codec B)
  exact (site_easy c ((raw.snd.snd.snd.fst.apply t.1).apply t.2)
    (fun a => (a.row.incoming t.1).1 t.2)).inl

theorem rankFee_emits :
    (rankCodec s).Emits (work s) (codec B).src (s.B (10^410)) rankFee := by
  have charge := Sized.request_emits s (Sized.key s)
  have start := charge.comp (station_easy c)
  have self := Emits.sum (fun i => charge.comp (own_easy c i))
  have others := Emits.sum (fun t => charge.comp (peer_easy c t))
  refine (((start.add self).add others).mono ?_).congr ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have size := (Sized.request_fast (Sized.key_fast s)).len_le
    diag_bound s [size,count_small s]
  · intro u i
    rw [rankFee,requests,Multiset.map_add,Multiset.map_add,Multiset.sum_add,
      Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton,Multiset.map_tab,
      Multiset.map_tab,Multiset.sum_tab,Multiset.sum_tab]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end
