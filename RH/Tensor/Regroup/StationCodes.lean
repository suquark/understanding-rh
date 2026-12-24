module
public import RH.Tensor.Regroup.Listing
public import RH.Tensor.Simulation.RingNames
import RH.Tactics.Diagonal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
open Codec RingHost
open scoped Classical
set_option exponentiation.threshold 5000

variable {K : Type} {H : ℕ}
local instance {s : Scale} : LinearOrder (Site s) := siteOrder s

namespace Sized
variable (s : Scale)

abbrev ranks := s.B (10^951)
abbrev shortEntry := Idx (ranks s)
abbrev short : Codec (shortEntry s) := Codec.pi fun _ : Fin 3 => fin (ranks s + 1)
abbrev work := s.B 20000
abbrev init := s.B (10^200)
abbrev time := s.B (10^400)
abbrev Key := Site s × Fin (2^s.B 115)
abbrev key : Codec (Key s) := (siteCodec s).prod (tiny _)

theorem entry_small : Nat.card (shortEntry s) ≤ 2 ^ s.B 10 := by
  rw [show shortEntry s = (Fin 3 → Fin (ranks s+1)) from rfl, Nat.card_fun, Nat.card_fin,
    Nat.card_fin]
  diag_bound s

theorem length : Nat.clog 2 (ranks s + 1) ≤ s.B 3 :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (by diag_bound s)

theorem local_pair :
    ((fin (ranks s+1)).prod (fin (ranks s+1))).len ≤ max 4 (work s) := by
  rw [len_prod,len_fin]
  exact (show _ ≤ work s by diag_bound s [length s]).trans (le_max_right ..)

theorem station_fast : (siteCodec s).Fast (work s) (s.B (10^8)) := by
  have h : Nat.clog 2 s.L ≤ s.B 3 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by diag_bound s)
  exact ((fast_word (Fin s.L)).prod (fast_fin _)).mono (by rw [Nat.card_fin]; diag_bound s [h])

theorem key_fast : (key s).Fast (work s) (init s) := by
  have h : Nat.clog 2 (Nat.card (Fin (2^s.B 115))) ≤ s.B 115 := by
    rw [Nat.card_fin,Nat.clog_le_iff_le_pow (by decide)]
  exact ((station_fast s).prod (fast_tiny _)).mono (by diag_bound s [h])

end Sized

open Sized

abbrev siteCode (a : Codec K) (s : Scale) : Codec (Claim K (Site s) (ranks s)) :=
  a.prod ((fin _).prod ((fin _).prod (siteCodec s)))
abbrev tableCode (a : Codec K) (s : Scale) : Codec (Pair K (Site s) (ranks s)) :=
  (siteCode a s).prod (short s)
abbrev requestCode (a : Codec K) (s : Scale) : Codec (Req K (Site s) (ranks s)) :=
  (siteCode a s).sum (tableCode a s)
abbrev rowCode (a : Codec K) (s : Scale) : Codec (Grant K (Site s) (ranks s)) :=
  (siteCode a s).prod (siteCodec s)
abbrev rankCostCode (a : Codec K) (s : Scale) :=
  columns (a.prod (fin (ranks s+1))) (siteCode a s)
abbrev billCode (a : Codec K) (s : Scale) : Codec (Bill K (Site s) (ranks s)) :=
  (rankCostCode a s).sum (tiny Unit)

theorem threshold_bit (a : Codec K) (s : Scale) (w : ℕ) :
    Bit w (billCode a s).src 1 threshold := by
  have start : Bit w (rankCostCode a s).src 0 limit :=
    ((Easy.id _).isLeft).congr (by rintro (_|_) <;> rfl)
  exact start.sumElim (Bit.const (k:=0) false)

theorem fault_emits {σ : Type} {w k : ℕ} {S : Signals σ} {T : σ → Prop}
    (h : Test w S k T) :
    (tiny Unit).Emits w S (k+1) (fun x => error (T x)) := by
  refine Emits.dense ?_ ?_ (by simp)
  · intro j i
    exact (h.bit.map (fun b => (if b then (0:ℤ) else 1).testBit i)).congr
      (by intro x; by_cases e : T x <;> simp [e,error])
  · intro x c
    unfold error
    split
    · simp
    · exact Nat.one_le_two_pow

namespace Sized
variable {s : Scale} {a : Codec K}

theorem request_fast (h : a.Fast (work s) (init s)) :
    (requestCode a s).Fast (work s) (time s) := by
  have z := fast_fin (w:=work s) (ranks s+1)
  have t := h.prod (z.prod (z.prod (station_fast s)))
  exact (t.sum (t.prod (Fast.pi (fun _ : Fin 3 => z)))).mono
    (by rw [Nat.card_fin]; diag_bound s [length s])

theorem row_fast (h : a.Fast (work s) (init s)) :
    (rowCode a s).Fast (work s) (time s) := by
  have z := fast_fin (w:=work s) (ranks s+1)
  exact ((h.prod (z.prod (z.prod (station_fast s)))).prod (station_fast s)).mono
    (by diag_bound s [length s])

theorem bill_fast (h : a.Fast (work s) (init s)) :
    (billCode a s).Fast (work s) (time s) := by
  have z := fast_fin (w:=work s) (ranks s+1)
  have t := h.prod (z.prod (z.prod (station_fast s)))
  have u : (tiny Unit).Fast (work s) 9 := by simpa using fast_tiny (w:=work s) Unit
  exact (((h.prod z).sum (t.sum (t.sum t))).sum u).mono (by diag_bound s [length s])

theorem request_emits (s : Scale) (a : Codec K) :
    (billCode a s).Emits (work s) (requestCode a s).src (time s) (requestFee (near s)) := by
  have x := Easy.id (w:=work s) (k:=0) (siteCode a s)
  have y := Easy.id (w:=work s) (k:=0) (tableCode a s)
  have raw : (siteCode a s).Easy (work s) (requestCode a s).src 1 basic :=
    fun i => ((x i).sumElim (y.fst i)).congr (by rintro (_|_) <;> rfl)
  have act : (tableCode a s).option.Easy (work s) (requestCode a s).src 0 active :=
    (Easy.id _).getRight?.congr (by rintro (_|_) <;> rfl)
  have nbr (j : Fin 3) : (siteCode a s).Easy (work s) (tableCode a s).src (s.B (10^8))
      (fun v => neighbor (near s) v j) := by
    have p := (near_easy s j).comp y.fst.snd.snd.snd
    rw [Nat.mul_zero,Nat.zero_add] at p
    exact (y.fst.fst.mono (Nat.zero_le _)).prod ((y.fst.snd.fst.mono (Nat.zero_le _)).prod
      (((y.snd.apply j).mono (Nat.zero_le _)).prod p))
  have step (j : Fin 3) : (rankCostCode a s).Emits (work s) (tableCode a s).src
      (s.B (10^8)+s.B (10^8)) (fun v => ticket (neighbor (near s) v j)) :=
    ticket_emits (nbr j) (s.B_pos _)
  have other := (Emits.sum (f:=fun j v => ticket (neighbor (near s) v j)) step).optionElim.comp act
  rw [Fintype.card_fin,Nat.mul_zero,Nat.zero_add] at other
  have first := ticket_emits (a:=a.prod (fin (ranks s+1))) raw le_rfl
  exact ((first.add other).inl (tiny Unit)).mono (by diag_bound s)

theorem row_emits (s : Scale) (a : Codec K) (hH : H ≤ 2 ^ init s) :
    (billCode a s).Emits (work s) (rowCode a s).src (time s) (rowFee H) := by
  have x := Easy.id (w:=work s) (k:=0) (rowCode a s)
  have c := x.fst
  have pair := c.snd.fst.prod c.snd.snd.fst
  have okay : Test (work s) (rowCode a s).src (s.B (10^300)) Allowed := by
    have valid := pair.gate_test (local_pair s) (fun t => t.2 < t.1)
    have pos := pair.gate_test (local_pair s) (fun t => 0 < t.2.val)
    exact (valid.and (pos.imp (test_order x.snd c.snd.snd.snd))).mono
      (by simp only [Nat.mul_zero]; diag_bound s)
  have prev' := pair.gate_easy (d:=fin (ranks s+1)) (local_pair s) (fun t => prev t.1 t.2)
  rw [Nat.mul_zero,Nat.zero_add] at prev'
  have n : (siteCode a s).Easy (work s) (rowCode a s).src 1 need :=
    (c.fst.mono (by decide)).prod ((c.snd.fst.mono (by decide)).prod
      (prev'.prod (x.snd.mono (by decide))))
  have hk : 1 ≤ init s := s.B_pos _
  have grants := reserve_emits ((c.fst.prod c.snd.snd.fst).mono (Nat.zero_le _))
    (c.mono (Nat.zero_le _)) (n.mono hk) hk hH
  exact (grants.sumElim (fault_emits okay)).mono (by diag_bound s)

end Sized

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Mark.PublicLabels
