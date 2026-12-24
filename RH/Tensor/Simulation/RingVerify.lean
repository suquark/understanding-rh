module
public import RH.Tensor.Simulation.RingPack
import RH.Tactics.Diagonal

/-! Slot zero evaluates the original local sign once. All slots check one
proposed neighbour state and all nonzero slots copy the internal predecessor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
open Codec
set_option exponentiation.threshold 6000
variable {s : Scale}

def Checks (a : View s) : Prop :=
  (a.1.1.2 = first s ∨ a.2.2 0 = a.2.1) ∧
  ∀ j : Fin s.L, a.1.1.2 = j → a.2.1 (some j) = (a.2.2 2) none

def read (a : View s) : Host.Site s := ((a.1.1.1, a.1.2), a.2.1)

open Classical in
def sign (a : View s) : ℤ :=
  if Checks a then (if a.1.1.2 = first s then Host.sign (read a) else 1) else 0

open Classical in
def table (u : Invoc s) : ℤ :=
  if u.1.2.2.2 then
    if u.1.2.2.1 = 0 ∧ u.2 = blank s then 1 else 0
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Table s :=
  fun v b i c => table ((v,b,i), c)

theorem sign_abs (a : View s) : |sign a| ≤ 1 := by
  unfold sign
  split_ifs
  · exact Host.sign_abs _
  · decide
  · decide

theorem table_abs (u : Invoc s) : |table u| ≤ 1 := by
  unfold table
  split_ifs
  · decide
  · decide
  by_cases he : ∃ a, encode a = u
  · obtain ⟨a,rfl⟩ := he
    rw [(easy_decode s 0).injective.extend_apply]
    exact sign_abs _
  · rw [Function.extend_apply' _ _ _ he]
    decide

theorem checked_nonzero (a : View s) (h : sign a ≠ 0) : Checks a := by
  classical
  exact of_not_not (fun hn => h (ite_eq_right hn))

theorem witness (h : Header s) (c : Cables s) (hi : h.2.2.2 = false)
    (hne : table (h,c) ≠ 0) :
    ∃ u, pack u = c ∧ Checks (h,u) := by
  simp only [table, hi, Bool.false_eq_true, ite_false] at hne
  by_cases he : ∃ a, encode a = (h,c)
  · obtain ⟨⟨h', u⟩, e⟩ := he
    change (h',pack u) = (h,c) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change Function.extend encode sign (fun _ => 0) (encode (h',u)) ≠ 0 at hne
    rw [(easy_decode s 0).injective.extend_apply] at hne
    exact ⟨u,rfl,checked_nonzero _ hne⟩
  · exact (hne (Function.extend_apply' _ _ _ he)).elim

theorem test_checks (s : Scale) (w : ℕ) :
    Test w (viewCodec s).src (s.B (3*peak)) Checks := by
  have ha := Easy.id (viewCodec s) (w := w) (k := 0)
  have hj := ha.fst.fst.snd
  have hstar := ha.snd.fst
  have he := (hj.eq_const (first s)).or ((ha.snd.snd.apply 0).eq hstar)
  have hflip := Host.test_all_fin (fun j =>
    (hj.eq_const j).imp ((hstar.apply (some j)).eq ((ha.snd.snd.apply 2).apply none)))
  exact (he.and hflip).mono (by
    rw [len_fin]
    diag_bound s [slot_len s, (fast_star s (w := w)).len_le, (Host.fast_state s w).len_le])

theorem digits_sign (s : Scale) (w : ℕ) :
    Digits w (viewCodec s).src (s.B (5*peak)) sign := by
  classical
  have ha := Easy.id (viewCodec s) (w := w) (k := 0)
  have hread : (Host.siteCodec s).Easy w (viewCodec s).src 0 read :=
    (ha.fst.fst.fst.prod ha.fst.snd).prod ha.snd.fst
  exact (Digits.ite (test_checks s w)
    (Digits.ite (ha.fst.fst.snd.eq_const (first s))
      ((Host.digits_sign s w).comp hread) (.const (k := 0) 1))
    (.const (k := 0) 0)).mono (by
      rw [len_fin, Nat.mul_zero]
      diag_bound s [slot_len s])

theorem verifier_digits (s : Scale) (w : ℕ) :
    Digits w (invocCodec s).src (s.B (6*peak)) (verifier s).run := by
  classical
  have h := Easy.id (invocCodec s) (w := w) (k := 0)
  have hp := h.fst.snd.snd
  have hn := (fast_view s).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s w)
  exact (Digits.ite (easy_bool_iff.mp hp.snd).test
    (Digits.ite ((hp.fst.eq_const 0).and (h.snd.eq_const (blank s)))
      (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero, len_fin]
      diag_bound s [s.pin_index_len, (cables_len s).le, (fast_invocCodec s (w := 0)).len_le])

theorem verifier_fast (s : Scale) : (verifier s).Fast :=
  ⟨fun _ _ _ _ => table_abs _, verifier_digits s 0⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.RingHost
