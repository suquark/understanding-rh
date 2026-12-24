module
public import RH.Tensor.Simulation.RingSpec
public import RH.Tensor.Separation.SoupCalculus
import RH.Tactics.Diagonal

/-! Rank stations in numerical address order, then by position. The
permutation implicit in a general word codec need not respect this order.
We compute the numerical address explicitly for the comparison test. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
set_option exponentiation.threshold 5000

def siteNumber (s : Scale) : Site s ≃ Fin (s.N * s.L) :=
  ((Host.site s).prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem number_val (s : Scale) (v : Site s) :
    (siteNumber s v).val = (Host.site s v.1).val * s.L + v.2.val := by
  rw [Nat.mul_comm (Host.site s v.1).val, add_comm _ v.2.val]
  rfl

abbrev siteOrder (s : Scale) : LinearOrder (Site s) :=
  LinearOrder.lift' (siteNumber s) (siteNumber s).injective

variable {σ : Type} {w : ℕ} {S : Signals σ} {s : Scale}

theorem addr_digits {u : σ → s.pid} (h : s.pidCodec.Easy w S 0 u) :
    NDigits w S 0 (fun x => (Host.site s (u x)).val) := by
  intro i
  change Bit w S 0 (fun x => (Host.site s (u x)).val.testBit i)
  by_cases hi : i < s.L
  · exact (h (⟨i,hi⟩ : Fin s.L)).congr (fun x => (Host.site_testBit (u x) i hi).symm)
  · exact (Bit.const false).congr
      (fun x => (Host.testBit_hi (Host.site s (u x)) (le_of_not_gt hi)).symm)

theorem test_order {u v : σ → Site s}
    (hu : (siteCodec s).Easy w S 0 u) (hv : (siteCodec s).Easy w S 0 v) :
    Test w S (s.B (10^8)) (fun x => (siteOrder s).lt (u x) (v x)) := by
  have size (v : Site s) : (siteNumber s v).val ≤ 2 ^ (s.L+s.L) := by
    rw [Nat.pow_add]
    exact (siteNumber s v).isLt.le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
  have num {z : σ → Site s} (h : (siteCodec s).Easy w S 0 z) :
      NDigits w S (s.B (10^7)) (fun x => (siteNumber s (z x)).val) := by
    have size' (x) : (Host.site s (z x).1).val * s.L + (z x).2.val ≤ 2^(s.L+s.L) := by
      rw [← number_val]; exact size _
    have mul := (addr_digits h.fst).mul (.const (k:=0) s.L) (s.L+s.L)
      (fun x => (Nat.le_add_right ..).trans (size' x))
    exact (((mul.add h.snd.fin_val (s.L+s.L) size').cast.congr
      (fun x => congrArg Nat.cast (number_val s (z x)).symm))).mono (by diag_bound s)
  exact ((num hu).lt (num hv) (s.L+s.L) (fun x => size _) (fun x => size _)).mono
    (by diag_bound s)

private theorem addr_prev {u : σ → s.pid} (h : s.pidCodec.Easy w S 0 u) :
    s.pidCodec.Easy w S (s.B (10^7))
      (fun x => (Host.site s).symm (Host.prev (Host.site s (u x)))) := by
  have d := addr_digits h
  have zero := d.eq (.const (k:=0) 0) s.L
    (fun x => (Host.site s (u x)).isLt.le) (fun _ => Nat.zero_le _)
  have sub := d.cast.sub (.const (k:=0) 1) (s.L+1) (by
    intro x
    have h' := (Host.site s (u x)).isLt
    rw [pow_succ]
    omega)
  have out := Digits.ite zero (Digits.const (k:=0) ((2:ℤ)^s.L - 1)) sub
  have conv : NDigits w S (s.B (10^7))
      (fun x => (Host.prev (Host.site s (u x))).val) := by
    apply (out.mono (by diag_bound s)).congr
    intro x
    have bound := (Host.site s (u x)).isLt
    simp only [Host.prev]
    split
    · rw [Int.natCast_sub (by omega), Int.natCast_pow]
      rfl
    · omega
  intro j
  exact conv.testBit (j : Fin s.L).val

private theorem addr_next {u : σ → s.pid} (h : s.pidCodec.Easy w S 0 u) :
    s.pidCodec.Easy w S (s.B (10^7))
      (fun x => (Host.site s).symm (next (Host.site s (u x)))) := by
  have step := (addr_digits h).add (.const (k:=0) 1) s.L
    (fun x => (Host.site s (u x)).isLt)
  have wrap := step.eq (.const (k:=0) (2^s.L)) s.L
    (fun x => (Host.site s (u x)).isLt) (fun _ => le_rfl)
  have out := Digits.ite wrap (Digits.const (k:=0) 0) step.cast
  have conv : NDigits w S (s.B (10^7)) (fun x => (next (Host.site s (u x))).val) := by
    apply (out.mono (by diag_bound s)).congr
    intro x
    simp only [next]
    split <;> rfl
  intro j
  exact conv.testBit (j : Fin s.L).val

theorem near_easy (s : Scale) (j : Dir) :
    (siteCodec s).Easy (s.B 20000) (siteCodec s).src (s.B (10^8))
      (fun p => near s p j) := by
  have z := Easy.id (w:=s.B 20000) (k:=0) (siteCodec s)
  have small : (fin s.L).len ≤ max 4 (s.B 20000) := by
    apply le_trans _ (le_max_right ..)
    rw [len_fin, Nat.clog_le_iff_le_pow (by decide)]
    diag_bound s
  rcases dirs j with rfl|rfl|rfl
  · have a := z.snd.gate_test small (fun j => j.val = 0)
    have b := z.snd.gate_easy (d:=fin s.L) small Host.prev
    rw [Nat.mul_zero,Nat.zero_add] at a b
    exact ((Easy.ite a (addr_prev z.fst) z.fst).mono (by diag_bound s)).prod
      (b.mono (by diag_bound s))
  · have a := z.snd.gate_test small (fun j => j.val + 1 = s.L)
    have b := z.snd.gate_easy (d:=fin s.L) small next
    rw [Nat.mul_zero,Nat.zero_add] at a b
    exact ((Easy.ite a (addr_next z.fst) z.fst).mono (by diag_bound s)).prod
      (b.mono (by diag_bound s))
  · have y : s.pidCodec.Easy (s.B 20000) (siteCodec s).src 2
        (fun t => s.neighbor t.1 t.2) := by
      intro i
      change Fin s.L at i
      have b := z.snd.gate small (fun t => decide (i = t))
      rw [Nat.mul_zero,Nat.zero_add] at b
      exact ((z.fst i).map₂ b (fun a c => if c then !a else a)).congr
        (fun x => by simp [Scale.pidCodec, Codec.word, Scale.neighbor])
    exact (y.mono (by diag_bound s)).prod (z.snd.mono (by diag_bound s))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
