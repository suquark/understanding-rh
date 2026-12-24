module
public import RH.Tensor.Regroup.Reports
public import RH.Tensor.Regroup.CostBounds
public import RH.Tensor.Regroup.ReportCodec
import RH.Tactics.Diagonal

/-!
Each displayed row has four port positions. An unused slot contributes
a self-pair and hence zero. A nondisk row has a second set of four
positions, checked only against rows with the same original part key.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Edges
open scoped Classical
variable {s : Scale} {B : RingHost.Bus s}

abbrev End (B : RingHost.Bus s) := Dart (BadPanel.Label s.mesoSize (Alphabet B))
abbrev Coord (B : RingHost.Bus s) := Socket (Token B) ⊕ (Full s × Socket (End B))

def limit (B : RingHost.Bus s) : Coord B → Bool := fun _ => false

def cut (u : Display B) (i : Port) : Socket (Token B) := (u.here i,u.there i)

def inside (u : Display B) : Socket (End B) → ℤ :=
  (badLetter (some u.letter)).elim 0 (socketCharge Env.sock)

def row (u : Display B) : Coord B → ℤ :=
  Sum.elim (socketCharge cut u)
    (fun a => if a.1 = u.part then inside u a.2 else 0)

theorem sum_cut (m : Multiset (Display B)) (d : Socket (Token B)) :
    (m.map row).sum (.inl d) = (m.map (socketCharge cut)).sum d := by
  simp only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def, row, Sum.elim_inl]

theorem sum_inside (m : Multiset (Display B)) (κ : Full s) (d : Socket (End B)) :
    (m.map row).sum (.inr (κ,d)) =
      ((badAt m κ).map (socketCharge Env.sock)).sum d := by
  rw [badAt, PublicHead.sum_filterMap]
  change _ = ((Jobs.fiber Display.part m κ).map inside).sum d
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    have h : Jobs.fiber Display.part (u ::ₘ m) κ =
        if u.part = κ then u ::ₘ Jobs.fiber Display.part m κ else Jobs.fiber Display.part m κ := by
      by_cases e : u.part = κ <;> simp [Jobs.fiber,e]
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, h]
    by_cases e : u.part = κ
    · simp [e,row]
    · simp [e,Ne.symm e,row]

theorem row_iff (m : Multiset (Display B)) :
    (∀ d, (m.map row).sum d ≤ ((limit B d).toNat : ℤ)) ↔
    InBal (m.bind (fun u => Multiset.tab (fun i => (u.here i,u.there i)))) ∧
    ∀ κ, Bal Env.sock (badAt m κ) := by
  change _ ↔ Bal cut m ∧ _
  rw [Sum.forall]
  refine and_congr ?_ ?_
  · simp only [limit,Bool.toNat_false,Nat.cast_zero,sum_cut,socketCharge_le_iff]
  · rw [Prod.forall]
    refine forall_congr' fun κ => ?_
    simp only [limit,Bool.toNat_false,Nat.cast_zero,sum_inside,socketCharge_le_iff]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Edges
end
end

/-! The two names compared across a cut use the same full path code.
At each step the site is read directly and its local index is looked up
in the letter. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
open Codec Separator Register
open scoped Classical
set_option exponentiation.threshold 6000

variable {s : Scale} {B : RingHost.Bus s}

abbrev tokenCodec (B : RingHost.Bus s) : Codec (Token B) :=
  (tiny (Dart B.kit.R)).prod ((Codec.pi (fun _ : Times s => PublicLabels.Sized.key s)).prod
    (tiny (Load s)))

theorem load_len (s : Scale) : (tiny (Load s)).len ≤ s.B 130 := by
  have hm : localSize s ≤ 2^s.B 120 := RankSep.padded_names s
  have ht : count s ≤ s.B 5 := RankSep.rounds_small s
  have hq : rate s ≤ 2^s.B 115 := by diag_bound s
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide), Nat.card_fun, Nat.card_fin, Nat.card_fin]
  diag_bound s [hm,ht,hq]

variable (c : Code B)
include c

theorem token_fast : (tokenCodec B).Fast (work s) (s.B (10^498)) := by
  have t := peer_len c
  have l := load_len s
  rw [len_tiny] at t l
  exact ((fast_tiny _).prod ((Fast.pi (fun _ : Times s => PublicLabels.Sized.key_fast s)).prod
    (fast_tiny _))).mono (by rw [Nat.card_fin]; diag_bound s [t,l,RankSep.rounds_small s])

private theorem path_easy {p : Display B → Track s} (hp : (track s).Easy (work s) (codec B).src 1 p)
    (g : Letter B → History s) :
    ((Codec.pi (fun _ : Times s => PublicLabels.Sized.key s)).prod (tiny (Load s))).Easy
      (work s) (codec B).src 1 (fun u => (fullPath (p u) (g u.letter),(g u.letter).2)) := by
  refine Easy.prod (easy_pi_iff.mpr fun j => ?_) (letter_gate c (fun a => (g a).2))
  exact (hp.apply j).prod (letter_gate c (fun a => (finProdFinEquiv.symm ((g a).1 j)).2))

theorem here_easy (i : Port) :
    (tokenCodec B).Easy (work s) (codec B).src (s.B (10^498)) (fun u => u.here i) := by
  have h := Easy.id (w:=work s) (k:=1) (codec B)
  exact ((letter_gate (a:=tiny (Dart B.kit.R)) c (fun a => (a.row.tile,i))).prod
    (path_easy c h.snd.snd.fst (fun a => RankSep.history (rate s) a.row.current))).mono (s.B_pos _)

theorem there_easy (i : Port) :
    (tokenCodec B).Easy (work s) (codec B).src (s.B (10^498)) (fun u => u.there i) := by
  have h := Easy.id (w:=work s) (k:=1) (codec B)
  exact ((h.snd.snd.snd.snd.fst.apply i).prod
    (path_easy c (h.snd.snd.snd.fst.apply i) (fun a => a.row.incoming i))).mono (s.B_pos _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Display
end
end

/-! Emit the two directions of each socket separately. Only the small
exceptional letter is used for a table lookup. The part key and the
full paths of the cuts are copied by their separate codecs. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Edges
open Codec Register
open scoped Classical
set_option exponentiation.threshold 6000
variable {s : Scale} {B : RingHost.Bus s} (c : Code B)

abbrev socketCodec (B : RingHost.Bus s) := (tiny (End B)).prod (tiny (End B))

abbrev codec (B : RingHost.Bus s) : Codec (Coord B) :=
  ((Display.tokenCodec B).prod (Display.tokenCodec B)).sum
    ((PublicLabels.Sized.key s).prod (socketCodec B))

include c

theorem end_len : (tiny (End B)).len ≤ s.B 200 := by
  have h := Alphabet.card c
  have hc : Nat.card (Map.RootCheck.Label s.mesoSize) ≤ (s.mesoSize+1+2)^45 * 2 :=
    Map.RootCheck.card
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide),End,Nat.card_prod,BadPanel.Label,
    Nat.card_prod,Nat.card_fin]
  diag_bound s [h,hc]

theorem bad_len : (tiny (BadLetter B)).len ≤ s.B 200 := by
  have x := Display.letter_len c
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide)] at x ⊢
  exact (Nat.card_le_card_of_injective
    (Sum.inr : BadLetter B → Letter B) Sum.inr_injective).trans x

theorem coord_fast : (codec B).Fast (work s) (s.B (10^499)) := by
  have h := end_len c
  rw [len_tiny] at h
  have f := Display.token_fast c
  have g := fast_tiny (w:=work s) (End B)
  exact ((f.prod f).sum ((PublicLabels.Sized.key_fast s).prod (g.prod g))).mono
    (by diag_bound s [h])

private theorem bad_emits :
    (socketCodec B).Emits (work s) (tiny (BadLetter B)).src 8
      (socketCharge Env.sock) := by
  have h := Easy.id (w:=work s) (k:=0) (tiny (BadLetter B))
  have z := (bad_len c).trans ((show s.B 200 ≤ work s by diag_bound s).trans (le_max_right 4 _))
  refine emits_socketCharge (k:=1) (fun i => ?_) le_rfl
  simpa only [Nat.mul_zero,Nat.zero_add,id_eq] using!
    h.gate_easy (d:=socketCodec B) z (fun y => y.sock i)

theorem inside_emits :
    (socketCodec B).Emits (work s) (Display.codec B).src (s.B (10^498)) inside := by
  have h := Display.letter_gate (a:=(tiny (BadLetter B)).option) c
    (fun a => badLetter (some a))
  exact ((bad_emits c).optionElim.comp h).mono (by
    rw [len_option]
    diag_bound s [bad_len c])

theorem charge_emits :
    (codec B).Emits (work s) (Display.codec B).src (s.B (10^499)) row := by
  have a := emits_socketCharge (c:=Display.tokenCodec B) (k:=s.B (10^498)) (sock:=cut (B:=B))
    (fun i => (Display.here_easy c i).prod (Display.there_easy c i)) (s.B_pos _)
  have b := (inside_emits c).tag ((Display.part_easy c).mono (s.B_pos (10^498)))
  refine ((a.sumElim b).mono (by diag_bound s : _ ≤ s.B (10^499))).congr ?_
  rintro u (d|⟨κ,d⟩)
  · rfl
  · simp only [row, Sum.elim_inr]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.Switch.Edges
end
end
