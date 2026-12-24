import RH.Digits.Multiplicity.WeightTagCore
import RH.Digits.Multiplicity.WeightTagTable

/-! Use a single horizontal cut for the row calculation. The support
of each local coefficient is taken before multiplying a scalar row. -/
namespace UniformDigits.Weight.Fan

open OneFan (Point Small Left Right left_step right_step away_third)
open TagStep (Rules)
open RowGrid (tests frames)

variable {R Ω : Type*} [CommRing R]
variable {D : OneBox.Layout} {a : D.layout.Fan} {d : Rules R Point Ω D.m}
variable {Γ : ℤ} {h : ℕ} {x y A lo hi : R} {S C : ℕ → R}

private theorem near_excluded {p : Point} (hb : OneBox.Far (a.coord p)) :
    ¬ Small D.layout.Z p := by
  intro hs
  exact D.outside hb (D.layout.near_H (a.near D.layout.Z_pos hs.1 hs.2))

private theorem upper {p : Point} (hu : Small D.layout.Z p ∨ Left a p)
    (hx : D.box.ξ ≤ p.1) : D.box.Plus (a.coord p) := by
  refine ⟨?_,hx⟩
  rcases hu with h|h
  · have hp : 1 / D.layout.Z ≤ D.box.ε := by
      change _ ≤ (2 + 2 * D.layout.M ^ 2) / D.layout.Z
      exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg D.layout.M]) D.layout.Z_pos.le
    have hl := hx.trans ((le_abs_self _).trans (h.1.trans hp))
    have hm := (div_le_iff₀ D.box.p.r_pos).mp hl
    rw [mul_comm] at hm
    have top : D.box.ρ ≤ 1/D.B^4 := one_div_le_one_div_of_le
      (pow_pos D.layout.B_pos _) (pow_le_pow_right₀ D.layout.B_one (by decide : 4 ≤ 10))
    have size : 16 * (1/D.B^4) ≤ 1/D.q := D.layout.k_width
    have low : 1 / D.q - 1 / D.B^4 ≤ D.box.ρ / 10 := hm.trans D.box.p.budget
    exact False.elim (by linarith only [top,size,low,D.box.p.radius])
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2.2.le) (sub_nonneg.mpr a.bounds.gap.le)

private theorem Table.letters (w : Table d a Γ h x y A lo hi S C) :
    OneTag.Letters (tests d a) (frames Ω D) lo hi := by
  have step := d.add (Rules.int_mul (Nat.zero_le _) w.digit Γ) w.label
  obtain ⟨low,high⟩ := w.cut.take step
  refine ⟨D.digits, ?_, ?_, ?_⟩
  · exact d.weak low fun _ _ hu _ => ⟨left_step hu.1,hu.2⟩
  · exact d.weak high fun _ _ hu _ => upper hu.1 hu.2
  · exact d.weak (w.cut.take w.one).2 fun _ _ hu _ => hu.1

private theorem Table.held (w : Table d a Γ h x y A lo hi S C) :
    Tag.Held (tests d a) (frames Ω D) ((Γ : R)*x+A) C := by
  have right : d.F (C 0) 0 (fun _ p =>
      OneBox.Far (a.coord p) → D.box.Right (a.coord p)) := by
    rw [w.init]
    refine d.weak w.right ?_
    intro _ p hu hb
    exact (right_step (a := a) (hu.imp_left fun hs =>
      hs.mono D.layout.H_pos D.layout.H_le_Z)).resolve_left
        (away_third (D := D) hb)
  constructor
  · intro n hn
    by_cases hz : n = 0
    · subst n
      exact d.weak right fun _ _ hu _ hb => .inl ⟨rfl, hu hb⟩
    have high := d.neg (w.above n (Nat.pos_of_ne_zero hz) hn)
    rw [neg_neg] at high
    exact d.weak high fun _ _ hu _ hb =>
      .inr (show RowGrid.closed D n _ from (hu.resolve_left (near_excluded hb)).le)
  · intro n hn
    by_cases ht : n = D.r
    · rw [w.rows n hn, ht, w.last]
      exact (tests d a).zero (Nat.zero_le _)
    by_cases hz : n = 0
    · subst n
      rw [BinomialRow.mix_zero]
      refine d.weak right ?_
      intro _ p hu _ hb
      change RowGrid.Below D 0 (a.coord p)
      rw [RowGrid.Below,RowGrid.start]
      exact D.box.right_below hb (hu hb)
    rw [w.rows n hn]
    exact d.weak (w.below n (Nat.pos_of_ne_zero hz) (lt_of_le_of_ne hn ht))
      fun _ _ hu _ hb => hu.resolve_left (near_excluded hb)

theorem Table.on_target (w : Table d a Γ h x y A lo hi S C) (hh : h ∣ D.m)
    (hr : D.r = OnePolynomial.r D.m h) :
    d.F (core D.m h (Γ : R) x A S C) D.m (fun _ p => ¬ RowGrid.selected D (a.coord p)) := by
  have tgt : OneTag.Target (frames Ω D) (fun i => i.2.val) := RowGrid.target D Ω
  have step (n k) : (tests d a).F (factor D.m h x n * A^k) 0
      (fun t => (frames Ω D t).Step) :=
    d.weak (w.coeff n k) fun _ _ hu _ => left_step hu
  have b := w.held.core_gain w.letters w.cut.sum tgt step Γ hh hr w.rows
  exact d.weak b fun _ p hu hp => hu ⟨a.coord p, hp⟩ rfl

end UniformDigits.Weight.Fan
