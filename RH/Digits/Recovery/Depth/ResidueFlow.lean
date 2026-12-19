module
public import RH.Digits.Recovery.Depth.ResidueGate
public import RH.Digits.Labels.ResidueRows
import RH.Digits.Recovery.Geometry.Support
import RH.Tactics.Pulse

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
open OAI.NumberTheory.Transcendence.Tensor Params
variable {q d h e : ℕ} {p : Params q} {E : Type} {V : View Plane E}
local notation "R" => ZMod (q ^ e)

theorem control_sufficient (hd : 0 < d) (hh : h ≤ 3*p.k) (P : Plane) :
    span p d h P ≤ p.S.support P := by
  have b := (slope_le p h d hd).trans (show 2*(p.k:ℝ) ≤ p.B^6000 by pulse_bound p)
  have nn := (Nat.cast_nonneg (α:=ℝ) p.k).trans (top_ge hh)
  exact max_le (((mul_le_mul_of_nonneg_left (le_abs_self _)
    (div_nonneg nn (by positivity))).trans (mul_le_mul_of_nonneg_right b
      (abs_nonneg _))).trans (p.S_horizontal P)) (p.S.support_nonneg P)

theorem gap_spare (hd : 0 < d) (hh : h ≤ 3*p.k) (P : Plane) :
    span p d h P ≤ p.Kup.support P ∨ span p d h P ≤ p.Kdown.support P := by
  have b := (slope_le p h d hd).trans (show 2*(p.k:ℝ) ≤ p.B^10 by pulse_bound p)
  have nn := (Nat.cast_nonneg (α:=ℝ) p.k).trans (top_ge hh)
  rcases le_or_gt (P 0) 0 with e | e
  · exact .inl (max_le ((mul_nonpos_of_nonneg_of_nonpos (div_nonneg nn (by positivity)) e).trans
      (p.Kup.support_nonneg P)) (p.Kup.support_nonneg P))
  have c := mul_le_mul_of_nonneg_right b e.le
  rcases le_total (slope P) (2*p.g) with h | h
  · exact .inl (max_le (c.trans (p.Kup_lower e h)) (p.Kup.support_nonneg P))
  · exact .inr (max_le (c.trans (p.Kdown_lower e ((neg_le_self (by have := p.g_pos; positivity)).trans h)))
      (p.Kdown.support_nonneg P))

variable [Fact q.Prime]

theorem gap_read {x y : E → R} (hd : 0 < d) (hh : h ≤ 3*p.k)
    (hx : V.Knows q x p.Kup.support) (hy : V.Knows q y p.Kdown.support)
    (ht : V.Knows q (x+y) (span p d h)) : V.Knows q x (span p d h) := by
  let z (b : Bool) := if b then x else y
  let pair (b : Bool) (P : Plane) := if b then p.Kup.support P else p.Kdown.support P
  have hs : ∀ i, V.Knows q (z i) (pair i) := by
    rintro (_|_) <;> first | exact hx | exact hy
  have eq : ∑ i, z i = x+y := by simp [z]
  have cp : ∀ i, View.Knows.OnCell (pair i) := by
    rintro (_|_) <;> first | exact ⟨p.Kup,rfl⟩ | exact ⟨p.Kdown,rfl⟩
  refine View.Knows.split (closed _ _ _) cp hs (eq.symm ▸ ht) ?_ true
  intro i P
  have a := gap_spare hd hh P
  cases i
  · rcases a with l | r
    · exact .inr (by rintro (_|_) h; exact (h rfl).elim; exact l)
    · exact .inl r
  · rcases a with l | r
    · exact .inl l
    · exact .inr (by rintro (_|_) h; exact r; exact (h rfl).elim)

omit [Fact q.Prime] in
theorem wall_cell (W : Walls p) (i : p.Bin) : View.Knows.OnCell (wall W i) :=
  ⟨p.Kcom ⊔ W.poly i,rfl⟩

theorem fan_read {x : p.Bin → E → R} (W : Walls p) (hd : 0 < d)
    (hh : h ≤ 3*p.k) (hx : ∀ i, V.Knows q (x i) (wall W i))
    (ht : V.Knows q (∑ i, x i) (span p d h)) (i : p.Bin) :
    V.Knows q (x i) (span p d h) := by
  refine View.Knows.split (closed _ _ _) (wall_cell W) hx ht ?_ i
  intro j P
  have b := span_bound hh hd P
  by_cases hj : P ∈ j.sector
  · exact .inr (fun u ne => b.trans (unique W hj u ne))
  · exact .inl (b.trans (escape W hj))

theorem filtered_read {X Y A B : E → R} {z : p.Bin → E → R}
    {x y w : p.Bin} (W : Walls p) (r : x.Retain y w (d+1))
    (hd : 0 < d) (hk : d+1 ≤ p.k) (hh : h+1 ≤ 3*p.k)
    (hx : V.Knows q X (span p 1 h)) (hy : V.Knows q Y (span p d h))
    (hxw : V.Knows q X (wall W x)) (hyw : V.Knows q Y (wall W y))
    (ha : V.Knows q A (wall W y)) (hb : V.Knows q B (wall W x))
    (hz : ∀ i, V.Knows q (z i) (wall W i))
    (ht : ∑ i, z i = X*A+B*Y) :
    V.Knows q (z w) (span p (d+1) (h+1)) := by
  classical
  obtain ⟨f,g,s,cf,cg,l,a,m,b,room,out⟩ := rates W r hd hk hh
  have p1 : V.Knows q (X*A) f := ((hx.join hxw (closed _ _ _) (wall_cell W x)).weaken l).mul (ha.weaken a)
  have p2 : V.Knows q (B*Y) g := (hb.weaken b).mul ((hy.join hyw (closed _ _ _) (wall_cell W y)).weaken m)
  have hit := View.Knows.partition s cf cg (wall_cell W) room hz p1 p2 ht w
  exact (hit.join (hz w) (by split <;> assumption) (wall_cell W w)).weaken out

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Rate
