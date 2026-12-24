import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The selected square in the binary residue test. All depths in this
file are in units of γ. The only square identified with its base in the
proof is that of the actual bit u. Formal parts of the input packets live
in the same commutative ring throughout, including across different pairs.
-/

namespace UniformDigits.BinarySquare

open Finset
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Region := Point → Prop
abbrev Bound := Point → ℝ

/-- T is the vertical scale, E the scale of the permutation supports.
The largest depth needed on a discarded piece is 2·2 + 1 = 5. -/
structure Profile where
  ψ : ℝ → ℝ
  η : ℝ
  χ : ℝ
  σ : ℝ
  T : ℝ
  E : ℝ
  eta : 0 < η
  chi : 0 < χ
  tiny : 12*χ ≤ η/8
  small : η*χ^2 ≤ 1
  gain : 4*σ ≤ η*χ^2
  period : 0 < T
  large : 1 ≤ E
  horizontal : 5 ≤ E*(η/8)
  convex : ∀ x y : ℝ, 2 * ψ ((x+y)/2) ≤ ψ x + ψ y
  lip : ∀ x y : ℝ, ψ x - ψ y ≤ |x - y|
  upper : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → ψ t ≤ t
  close : ∀ x y t : ℝ, x+y = 2*t → 1+η/4 ≤ t → t ≤ 2-η/4 →
    ψ x + ψ y < 2*ψ t + η*χ^2 →
    |x-t| < 3*χ/2 ∧ |y-t| < 3*χ/2 ∧ |x/(2*t) - 1/2| < 3*χ/4

def five : Bound := fun _ => 5
def half (P : Point) : Point := (P.1/2, P.2/2)

namespace Profile
variable (p : Profile)

def gap := p.η*p.χ^2
def line (P : Point) := p.ψ P.1
def base (P : Point) := 2 * p.ψ (P.1/2)
def strict (P : Point) := p.base P + p.gap
def band (a s : ℝ) := 1+a ≤ s ∧ s ≤ 2-a
def core (P : Point) := band (p.η/8) P.1
def inner (P : Point) := band (p.η/4) P.1
def pair (P : Point) := band (p.η/4) (P.1/2)
def good (P : Point) := band (p.η/2) (P.1/2)
def boost (P : Point) := band (2*p.η) (P.1/2) ∧ 0 ≤ P.2 ∧ P.2 ≤ P.1*p.T
def support (P : Point) := p.E * max (3*|P.1|) (-4*P.2)

variable {p} {P Q : Point}

theorem pair_range (h : p.pair P) : 1 ≤ P.1/2 ∧ P.1/2 ≤ 2 :=
  ⟨by linarith [p.eta, h.1], by linarith [p.eta, h.2]⟩

theorem base_le (h : p.pair P) : p.base P ≤ 4 := by
  obtain ⟨hl, hr⟩ := pair_range h
  unfold base
  linarith [p.upper _ hl hr]

theorem strict_le (h : p.pair P) : p.strict P ≤ 5 := by
  unfold strict gap
  linarith [base_le h, p.small]

theorem good_pair (h : p.good P) : p.pair P :=
  ⟨by linarith [p.eta, h.1], by linarith [p.eta, h.2]⟩

theorem boost_good (h : p.boost P) : p.good P :=
  ⟨by linarith [p.eta, h.1.1], by linarith [p.eta, h.1.2]⟩

theorem boost_pair (h : p.boost P) : p.pair P :=
  good_pair (boost_good h)

theorem close_pair (h : p.pair (P+Q))
    (h' : p.line P + p.line Q < p.strict (P+Q)) :
    p.core P ∧ p.core Q ∧ |P.1 / (P+Q).1 - 1/2| < p.χ := by
  obtain ⟨hx, hy, hf⟩ := p.close P.1 Q.1 ((P+Q).1/2)
    (by rw [Prod.fst_add]; ring) h.1 h.2 h'
  rw [show 2*((P+Q).1/2) = (P+Q).1 by ring] at hf
  obtain ⟨hl, hr⟩ := h
  rw [abs_lt] at hx hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hf.trans ?_⟩ <;> linarith [p.tiny, p.chi]

theorem close_good (h : p.good (P+Q))
    (h' : p.line P + p.line Q < p.strict (P+Q)) : p.inner P := by
  obtain ⟨hx, -, -⟩ := p.close P.1 Q.1 ((P+Q).1/2)
    (by rw [Prod.fst_add]; ring) (good_pair h).1 (good_pair h).2 h'
  obtain ⟨hl, hr⟩ := h
  rw [abs_lt] at hx
  exact ⟨by linarith [p.tiny, p.chi], by linarith [p.tiny, p.chi]⟩

end Profile

/-- `read x f` means one global certificate whose nonnegative depth
dominates f. The lower bound f itself need not be continuous. In the
product rule the two certificates are fixed before P and Q vary. -/
structure Rules (R : Type*) [CommRing R] where
  read : R → Bound → Prop
  zero : read 0 (fun P => 5 + |P.1|)
  centre : ∀ x, read x (fun _ => 0)
  weaken : ∀ {x f g}, read x f → (∀ P, g P ≤ f P) → read x g
  join : ∀ {x f g}, read x f → read x g → read x (fun P => max (f P) (g P))
  add : ∀ {x y f}, read x f → read y f → read (x+y) f
  sub : ∀ {x y f}, read x f → read y f → read (x-y) f
  mul : ∀ {x y f g h}, read x f → read y g →
    (∀ P Q, h (P+Q) ≤ f P + g Q) → read (x*y) h
  square : ∀ {x f}, read x f → read (x^2) (fun P => 2*f (half P))

variable {R : Type*} [CommRing R] {d : Rules R} {p : Profile}

open scoped Classical in
def onRegion (S : Region) (f : Bound) (P : Point) : ℝ := if S P then f P else 0

def Rules.on (d : Rules R) (x : R) (S : Region) (f : Bound) :=
  d.read x (onRegion S f)

namespace Rules

variable {x y : R} {S U : Region} {f g h : Bound}

theorem restrict (hx : d.read x f) (le : ∀ P, S P → g P ≤ f P) : d.on x S g := by
  refine d.weaken (d.join hx (d.centre x)) ?_
  intro P
  unfold onRegion
  split
  · exact (le P ‹_›).trans (le_max_left ..)
  · exact le_max_right ..

theorem narrow (hx : d.on x S f) (sub : ∀ P, U P → S P) : d.on x U f :=
  restrict hx fun P hu => by simp [onRegion, sub P hu]

theorem product (hx : d.read x f) (hy : d.read y g)
    (le : ∀ P Q, S (P+Q) → h (P+Q) ≤ f P + g Q) : d.on (x*y) S h := by
  refine d.mul (d.join hx (d.centre x)) (d.join hy (d.centre y)) ?_
  intro P Q
  unfold onRegion
  split
  · exact (le P Q ‹_›).trans (add_le_add (le_max_left ..) (le_max_left ..))
  · exact add_nonneg (le_max_right ..) (le_max_right ..)

theorem sum {ι : Type*} [Fintype ι] {v : ι → R} (bound : ∀ P, f P ≤ 5 + |P.1|)
    (hv : ∀ i, d.read (v i) f) : d.read (∑ i, v i) f := by
  classical
  suffices ∀ s : Finset ι, d.read (∑ i ∈ s, v i) f from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using d.weaken d.zero bound
  | @insert a s ha ih => rw [sum_insert ha]; exact d.add (hv a) ih

theorem sum_on {ι : Type*} [Fintype ι] {v : ι → R} (bound : ∀ P, S P → f P ≤ 5)
    (hv : ∀ i, d.on (v i) S f) : d.on (∑ i, v i) S f := by
  refine sum ?_ hv
  intro P
  unfold onRegion
  split
  · exact (bound P ‹_›).trans (le_add_of_nonneg_right (abs_nonneg _))
  · exact add_nonneg (by norm_num) (abs_nonneg _)

end Rules

open Profile

/-- Each packet carries the same formal part z into every pair. The
support h of its holding polytope is counted on both summands. -/
structure Packet (d : Rules R) (p : Profile) where
  x : R
  z : R
  h : Bound
  nonneg : ∀ P, 0 ≤ h P
  held : d.read x h
  main : d.read z (fun P => max (h P) (p.line P))
  rest : d.read (x-z) h
  inside : d.on (x-z) p.core five

/-- The input read gives the smaller of the two requested depths.
We can also use the holding for either depth. Their maximum therefore supplies the split. -/
def packetOfSplit (d : Rules R) (p : Profile) (x z : R) (h r : Bound)
    (hh : ∀ P, 0 ≤ h P)
    (high : ∀ P, p.core P → 5 ≤ r P)
    (held : d.read x h) (mask : d.read x (fun P => max 0 (min (p.line P) (r P))))
    (split : d.read x (fun P => min (max (h P) (p.line P)) (max (h P) (r P))) →
      d.read z (fun P => max (h P) (p.line P)) ∧ d.read (x-z) (fun P => max (h P) (r P))) :
    Packet d p := by
  have lo : d.read x (fun P => min (max (h P) (p.line P)) (max (h P) (r P))) := by
    refine d.weaken (d.join held mask) ?_
    intro P
    rw [← max_min_distrib_left]
    exact max_le_max le_rfl (le_max_right ..)
  have main := (split lo).1
  have rest := (split lo).2
  exact ⟨x,z,h,hh,held,main,d.weaken rest (fun _ => le_max_left ..),
    Rules.restrict rest (fun P hp => (high P hp).trans (le_max_right ..))⟩


/- Place zeros in the unused positions of a partial sum. The formal
part is the same indeterminate on every occurrence of a retained packet. -/
open scoped Classical in
def Packet.pick (x : Packet d p) (a : Prop) : Packet d p :=
  if a then x else
    let h := fun P => max (x.h P) 5
    have hz : d.read 0 (fun P => max (h P) (p.line P)) := by
      have m := d.sub x.main x.main
      rw [sub_self] at m
      refine d.weaken (d.join m d.zero) fun P => max_le ?_ ?_
      · exact max_le ((le_max_left ..).trans (le_max_left ..))
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right ..))
      · exact (le_max_right ..).trans (le_max_left ..)
    have weak := d.weaken hz (g := h) fun _ => le_max_left ..
    ⟨0, 0, h, fun P => (x.nonneg P).trans (le_max_left ..), weak, hz,
      by rw [sub_self]; exact weak, by
        rw [sub_self]
        exact Rules.restrict weak fun _ _ => le_max_right ..⟩

theorem Packet.pick_light {x : Packet d p} {a : Prop} {P : Point}
    (h : (x.pick a).h P < 5) : a ∧ x.h P < 5 := by
  by_cases ha : a
  · exact ⟨ha, by simpa only [Packet.pick, ite_eq_left ha] using h⟩
  · simp only [Packet.pick, ite_eq_right ha] at h
    exact (not_lt.mpr (le_max_right ..) h).elim

/-- The geometric tests contain no read on a difference of products.
The two small-support hypotheses concern only the individual holdings.
`sector` includes both endpoint rays of the selected interval. -/
structure Cut (g : ℝ) (br : Bool) {d : Rules R} {p : Profile} (x y : Packet d p) where
  w : R
  pass : Prop
  sector : Region
  other : Fin 2 → R
  skip : ¬pass → w = 0
  total : pass → x.x*y.x = w + ∑ i, other i
  kept : pass → d.on w (fun P => p.pair P ∧ ¬sector P) five
  drop : pass → ∀ i, d.on (other i) (fun P => p.pair P ∧ sector P) five
  pin : ∀ P Q, p.pair (P+Q) → pass → sector (P+Q) → x.h P < 5 → y.h Q < 5 →
    |P.1 - (P+Q).1/2| ≤ 12*p.χ
  retain : ∀ P Q, x.h P < 5 → y.h Q < 5 →
    p.core P → p.core Q → |P.1 / (P+Q).1 - 1/2| < p.χ → pass ∧ sector (P+Q)

namespace Cut
variable {g : ℝ} {br : Bool} {x y : Packet d p} (c : Cut g br x y)

def inside (P : Point) := p.pair P ∧ (c.pass ∧ c.sector P)
def outside (P : Point) := p.pair P ∧ ¬(c.pass ∧ c.sector P)

theorem discarded : d.on (x.x*y.x-c.w) c.inside five := by
  by_cases hp : c.pass
  · rw [c.total hp, add_sub_cancel_left]
    exact Rules.sum_on (fun _ _ => le_rfl)
      (fun i => Rules.narrow (c.drop hp i) fun _ a => ⟨a.1,a.2.2⟩)
  · exact Rules.restrict (d.centre _) fun _ h => (hp h.2.1).elim

theorem not_kept : d.on c.w c.outside five := by
  by_cases hp : c.pass
  · exact Rules.narrow (c.kept hp) fun _ h => ⟨h.1,fun hs => h.2 ⟨hp,hs⟩⟩
  · rw [c.skip hp]
    exact Rules.restrict d.zero fun P _ => le_add_of_nonneg_right (abs_nonneg P.1)

theorem pinned {P Q : Point} (h : c.inside (P+Q)) (hx : x.h P < 5) (hy : y.h Q < 5) :
    p.core P ∧ p.core Q := by
  have hh := abs_le.mp (c.pin P Q h.1 h.2.1 h.2.2 hx hy)
  obtain ⟨hl, hr⟩ := h.1
  rw [Prod.fst_add] at hl hr hh
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [p.tiny]

theorem identity : c.w-x.z*y.z = (x.x-x.z)*y.x + x.z*(y.x-y.z) - (x.x*y.x-c.w) := by
  ring

theorem inside_read : d.on (c.w-x.z*y.z) c.inside five := by
  rw [c.identity]
  refine d.sub (d.add ?_ ?_) c.discarded
  · refine Rules.product (d.join x.rest x.inside) y.held ?_
    intro P Q h
    rcases le_or_gt 5 (x.h P) with hx | hx
    · exact (hx.trans (le_max_left ..)).trans (le_add_of_nonneg_right (y.nonneg Q))
    rcases le_or_gt 5 (y.h Q) with hy | hy
    · exact hy.trans (le_add_of_nonneg_left ((x.nonneg P).trans (le_max_left ..)))
    have hi := (c.pinned h hx hy).1
    exact (show 5 ≤ max (x.h P) (onRegion p.core five P) by
      rw [onRegion, ite_eq_left hi]; exact le_max_right ..).trans
      (le_add_of_nonneg_right (y.nonneg Q))
  · refine Rules.product x.main (d.join y.rest y.inside) ?_
    intro P Q h
    have nn : 0 ≤ max (x.h P) (p.line P) := (x.nonneg P).trans (le_max_left ..)
    rcases le_or_gt 5 (x.h P) with hx | hx
    · exact (hx.trans (le_max_left ..)).trans (le_add_of_nonneg_right
        ((y.nonneg Q).trans (le_max_left ..)))
    rcases le_or_gt 5 (y.h Q) with hy | hy
    · exact (hy.trans (le_max_left ..)).trans (le_add_of_nonneg_left nn)
    have hi := (c.pinned h hx hy).2
    exact (show 5 ≤ max (y.h Q) (onRegion p.core five Q) by
      rw [onRegion, ite_eq_left hi]; exact le_max_right ..).trans (le_add_of_nonneg_left nn)

/-- Away from the retained sector, a cheap decomposition would force
both slopes to be accepted and the output to lie inside the sector. -/
theorem outside_formal :
    d.on (x.z*y.z) c.outside p.strict := by
  refine Rules.product x.main y.main ?_
  intro P Q h
  by_contra! small
  have hx := (x.nonneg P).trans (le_max_left (x.h P) (p.line P))
  have hy := (y.nonneg Q).trans (le_max_left (y.h Q) (p.line Q))
  have low := small.trans_le (strict_le h.1)
  have xs : x.h P < 5 := (le_max_left ..).trans_lt
    ((le_add_of_nonneg_right hy).trans_lt low)
  have ys : y.h Q < 5 := (le_max_left ..).trans_lt
    ((le_add_of_nonneg_left hx).trans_lt low)
  obtain ⟨a,b,r⟩ := close_pair h.1
    ((add_le_add (le_max_right ..) (le_max_right ..)).trans_lt small)
  exact h.2 (c.retain P Q xs ys a b r)

/-- A single error bound suffices for every pair, including omitted pairs.
The base bound will come from the square of a single formal column. -/
theorem star_gap : d.on (c.w-x.z*y.z) p.pair p.strict := by
  have e : d.on c.w c.outside p.strict :=
    Rules.restrict c.not_kept fun P h => by
      rw [onRegion, ite_eq_left h]
      exact strict_le h.1
  refine Rules.restrict (d.join c.inside_read (d.sub e c.outside_formal)) ?_
  intro P hp
  by_cases k : c.pass ∧ c.sector P
  · exact le_max_of_le_left (by
      rw [onRegion, ite_eq_left (show c.inside P from ⟨hp,k⟩)]
      exact strict_le hp)
  · exact le_max_of_le_right (by
      rw [onRegion, ite_eq_left (show c.outside P from ⟨hp,k⟩)])

end Cut

/-- A fan has one fixed list of input packets, with no ordering or
nonemptiness assumption. Empty sums are supported by the zero rule. -/
structure Fan (d : Rules R) (p : Profile) where
  n : ℕ
  piece : Fin n → Packet d p

namespace Profile

theorem line_bound (p : Profile) (P : Point) : p.line P ≤ 5 + |P.1| := by
  have h := p.lip P.1 1
  have b := abs_sub P.1 1
  rw [abs_one] at b
  unfold line
  linarith [p.upper 1 le_rfl (by norm_num)]

end Profile

namespace Fan
variable (x y : Fan d p) {g : ℝ} {br : Bool}

def pick (S : Fin x.n → Prop) : Fan d p := ⟨x.n, fun i => (x.piece i).pick (S i)⟩

def val := ∑ i, (x.piece i).x
def part := ∑ i, (x.piece i).z
def table (c : ∀ i j, Cut g br (x.piece i) (y.piece j)) := ∑ i, ∑ j, (c i j).w

theorem at_line : d.read x.part p.line :=
  Rules.sum p.line_bound fun i => d.weaken (x.piece i).main fun _ => le_max_right ..

theorem at_core : d.on (x.val-x.part) p.core five := by
  rw [val, part, ← sum_sub_distrib]
  exact Rules.sum_on (fun _ _ => le_rfl) fun i => (x.piece i).inside

theorem read (c : ∀ i j, Cut g br (x.piece i) (y.piece j)) :
    d.on (x.table y c - x.part*y.part) p.pair p.strict := by
  have hs : ∀ P, p.pair P → p.strict P ≤ 5 := fun _ h => strict_le h
  unfold table part
  rw [sum_mul, ← sum_sub_distrib]
  refine Rules.sum_on hs ?_
  intro i
  rw [mul_sum, ← sum_sub_distrib]
  exact Rules.sum_on hs fun j => (c i j).star_gap

end Fan

namespace Profile
variable {P Q : Point}

theorem hpay (p : Profile) (P : Point) : p.E*|P.1| ≤ p.support P := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [p.large])
  exact le_max_of_le_left (by linarith [abs_nonneg P.1])

theorem hshift (p : Profile) (P : Point) : |P.1| ≤ p.support P :=
  (le_mul_of_one_le_left (abs_nonneg _) p.large).trans (p.hpay P)

theorem shifts (h : p.support P < 5) : |P.1| ≤ p.η/8 :=
  (lt_of_mul_lt_mul_left (((p.hpay P).trans_lt h).trans_le p.horizontal)
    (by linarith [p.large] : 0 ≤ p.E)).le

theorem shift_pair (h : p.support P < 5) (good : p.good (P+Q)) : p.pair Q := by
  obtain ⟨ha,hb⟩ := abs_le.mp (shifts h)
  obtain ⟨hl,hr⟩ := good
  rw [Prod.fst_add] at hl hr
  constructor <;> linarith [p.eta]

theorem shift_core (h : p.support P < 5) (hi : p.inner (P+Q)) : p.core Q := by
  obtain ⟨ha,hb⟩ := abs_le.mp (shifts h)
  obtain ⟨hl,hr⟩ := hi
  rw [Prod.fst_add] at hl hr
  constructor <;> linarith

theorem pay_line (p : Profile) (P Q : Point) : p.line (P+Q) ≤ p.support P + p.line Q := by
  have l := p.lip (P.1+Q.1) Q.1
  rw [add_sub_cancel_right] at l
  unfold line
  rw [Prod.fst_add]
  linarith [p.hshift P]

theorem pay_base (p : Profile) (P Q : Point) : p.base (P+Q) ≤ p.support P + p.base Q := by
  have l := p.lip ((P.1+Q.1)/2) (Q.1/2)
  rw [show (P.1+Q.1)/2-Q.1/2 = P.1/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  unfold base
  rw [Prod.fst_add]
  linarith [p.hshift P]

end Profile

/-- The ring map acts on the entire vector. Its matrix entries are
signals since the permutation itself can depend on the assignment. -/
structure Movement (d : Rules R) (p : Profile) (Λ : Type*) [Fintype Λ] where
  perm : (Λ → R) →+* (Λ → R)
  entry : Λ → Λ → R
  matrix : ∀ (v : Λ → R) i, perm v i = ∑ j, entry i j * v j
  held : ∀ i j, d.read (entry i j) p.support

variable {Λ : Type*} [Fintype Λ]

namespace Movement

variable (m : Movement d p Λ) {v : Λ → R}

theorem line (hv : ∀ j, d.read (v j) p.line) (i : Λ) :
    d.read (m.perm v i) p.line := by
  rw [m.matrix]
  exact Rules.sum p.line_bound fun j => d.mul (m.held i j) (hv j) p.pay_line

theorem shift {S U : Region} {f : Bound} (hv : ∀ j, d.on (v j) S f)
    (bound : ∀ P, U P → f P ≤ 5)
    (move : ∀ P Q, p.support P < 5 → U (P+Q) → S Q)
    (pay : ∀ P Q, f (P+Q) ≤ p.support P + f Q) (i : Λ) : d.on (m.perm v i) U f := by
  rw [m.matrix]
  refine Rules.sum_on bound fun j => Rules.product (m.held i j)
    (d.join (hv j) (d.centre _)) ?_
  intro P Q h
  rcases le_or_gt 5 (p.support P) with hP | hP
  · exact ((bound _ h).trans hP).trans (le_add_of_nonneg_right (le_max_right ..))
  · rw [onRegion, ite_eq_left (move P Q hP h)]
    exact (pay P Q).trans (add_le_add le_rfl (le_max_left ..))

theorem inner (hv : ∀ j, d.on (v j) p.core five) (i : Λ) : d.on (m.perm v i) p.inner five :=
  m.shift hv (fun _ _ => le_rfl) (fun _ _ => shift_core)
    (fun P _ => le_add_of_nonneg_left ((abs_nonneg _).trans (p.hshift P))) i

theorem good (hv : ∀ j, d.on (v j) p.pair p.strict) (i : Λ) :
    d.on (m.perm v i) p.good p.strict :=
  m.shift hv (fun _ h => strict_le (good_pair h)) (fun _ _ => shift_pair)
    (fun P Q => by unfold Profile.strict; rw [← add_assoc]; exact add_le_add (p.pay_base P Q) le_rfl) i

end Movement

namespace Profile

theorem inner_core {P : Point} (h : p.inner P) : p.core P :=
  ⟨by linarith [p.eta, h.1], by linarith [p.eta, h.2]⟩

theorem error_product {x y : R} (hx : d.read x p.line) (hi : d.on x p.inner five)
    (hy : d.read y p.line) : d.on (x*y) p.good p.strict := by
  refine Rules.product (d.join hx hi) (d.join hy (d.centre y)) ?_
  intro P Q h
  rcases le_or_gt (p.strict (P+Q)) (p.line P+p.line Q) with high | low
  · exact high.trans (add_le_add (le_max_left ..) (le_max_left ..))
  · have hp := close_good h low
    rw [onRegion, ite_eq_left hp]
    exact ((strict_le (good_pair h)).trans (le_max_right ..)).trans
      (le_add_of_nonneg_right (le_max_right ..))

def improved (p : Profile) (P : Point) := 2*(1+p.σ)*p.ψ (P.1/2)

end Profile

/-! The two geometric implications in `Cut` from the slope test.
The constants δ and (1+U)δ bound a coordinate and a vertical error,
respectively, when a point of small support misses its own sector. -/

structure Grid (p : Profile) where
  g : ℝ
  w : ℝ
  U : ℝ
  δ : ℝ
  pos : 0 < g
  range : 0 ≤ U
  smallg : g ≤ 1
  pay : 40 ≤ p.E*g
  nonneg : 0 ≤ δ
  small : δ < 1
  thin : w ≤ g/4
  width : 8*w < g*p.χ
  noise : (1+U)*δ ≤ w

structure Bin where
  lo : ℝ
  hi : ℝ
  sorted : lo ≤ hi

def Bin.mem (I : Bin) (a : ℝ) := I.lo ≤ a ∧ a ≤ I.hi

namespace Grid
variable (G : Grid p)

def valid (I : Bin) := -G.U ≤ I.lo ∧ I.hi ≤ G.U ∧ I.hi-I.lo ≤ G.w
def pass (_br : Bool) (I J : Bin) := G.valid I ∧ G.valid J ∧
  I.hi ≤ -G.g ∧ G.g ≤ J.lo

def sector (_ : Grid p) (I J : Bin) (P : Point) :=
  ((1/2+2*p.χ)*I.hi + (1/2-2*p.χ)*J.lo)*P.1 ≤ P.2 ∧
    P.2 ≤ ((1/2-2*p.χ)*I.hi + (1/2+2*p.χ)*J.lo)*P.1

/-- The omitted packets have a copy at the horizontal site. Thus a
light input on the inner strip belongs to a selected cell, regardless
of the vertical coordinate of the other input. -/
structure Local (x : Packet d p) (I : Bin) : Prop where
  grid : ∀ P, x.h P < 5 → p.core P → G.valid I
  cone : G.valid I → ∀ P, x.h P < 5 →
    (0 < P.1 ∧ I.mem (P.2/P.1)) ∨ (|P.1| ≤ G.δ ∧ |P.2| ≤ G.δ)

variable {G} {P Q : Point} {I J : Bin} {x y : Packet d p}

theorem width_pos (G : Grid p) : 0 ≤ G.w :=
  le_trans (mul_nonneg (by linarith only [G.range] : 0 ≤ 1+G.U) G.nonneg) G.noise

theorem Local.min_first (lx : G.Local x I) (hi : G.valid I) (hx : x.h P < 5) :
    -1 ≤ P.1 := by
  rcases lx.cone hi P hx with ⟨pos,_⟩ | ⟨small,_⟩
  · linarith
  · linarith only [(abs_le.mp small).1,G.small]

theorem Local.endpoint (lx : G.Local x I) (hi : G.valid I) (hx : x.h P < 5)
    {a s : ℝ} (ha : I.mem a) (hs : 2 ≤ s) (hp : P.1 ≤ s+1) :
    |P.2 - a*P.1| ≤ 2*s*G.w := by
  rcases lx.cone hi P hx with ⟨pos,l,r⟩ | ⟨u,v⟩
  · have near : |P.2/P.1 - a| ≤ G.w := by
      rw [abs_le]; constructor <;> linarith only [l,r,ha.1,ha.2,hi.2.2]
    have e := mul_le_mul near (show P.1 ≤ 2*s by linarith) pos.le G.width_pos
    rwa [← abs_of_pos pos,← abs_mul,sub_mul,abs_of_pos pos,div_mul_cancel₀ _ pos.ne',
      mul_comm G.w] at e
  · have r := mul_le_mul (show |a| ≤ G.U from abs_le.mpr
        ⟨hi.1.trans ha.1,ha.2.trans hi.2.1⟩) u (abs_nonneg _) G.range
    rw [← abs_mul] at r
    exact (abs_sub _ _).trans (by
      linarith only [r,v,G.noise,mul_le_mul_of_nonneg_right hs G.width_pos,G.width_pos])

/-- Multiply the error in the horizontal coordinate by the distance
between the two inner endpoints. Both implications use this bound. -/
theorem horizontal {br : Bool} (lx : G.Local x I) (ly : G.Local y J)
    (hp : G.pass br I J) (hx : x.h P < 5) (hy : y.h Q < 5) (hs : 2 ≤ P.1+Q.1) :
    |P.2+Q.2-I.hi*P.1-J.lo*Q.1| ≤ 4*(P.1+Q.1)*G.w ∧
    4*(P.1+Q.1)*G.w < (J.lo-I.hi)*(P.1+Q.1)*p.χ/4 := by
  have ax := lx.endpoint hp.1 hx (a:=I.hi) ⟨I.sorted,le_rfl⟩ hs
    (by linarith only [ly.min_first hp.2.1 hy])
  have ay := ly.endpoint hp.2.1 hy (a:=J.lo) ⟨le_rfl,J.sorted⟩ hs
    (by linarith only [lx.min_first hp.1 hx])
  have sep : 2*G.g ≤ J.lo-I.hi := by linarith only [hp.2.2.1,hp.2.2.2]
  rw [abs_le] at ax ay ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [ax.1,ay.1]
  · linarith only [ax.2,ay.2]
  · have a : 16*G.w < (J.lo-I.hi)*p.χ := by
      linarith only [G.width,mul_le_mul_of_nonneg_right sep p.chi.le]
    linarith only [mul_lt_mul_of_pos_right a (show 0 < P.1+Q.1 by linarith)]


theorem Local.pick (a : Prop) (lx : G.Local x I) : G.Local (x.pick a) I where
  grid P h := lx.grid P (Packet.pick_light h).2
  cone hi P h := lx.cone hi P (Packet.pick_light h).2

theorem pin {branch : Bool} (lx : G.Local x I) (ly : G.Local y J)
    (h : p.pair (P+Q)) (hp : G.pass branch I J) (hs : G.sector I J (P+Q))
    (hx : x.h P < 5) (hy : y.h Q < 5) : |P.1-(P+Q).1/2| ≤ 12*p.χ := by
  obtain ⟨sl,sr⟩ := pair_range h
  rw [Prod.fst_add] at sl sr ⊢
  have gap : 0 < J.lo-I.hi := by linarith only [hp.2.2.1,hp.2.2.2,G.pos]
  have e := horizontal lx ly hp hx hy (by linarith)
  obtain ⟨l,r⟩ := hs
  rw [Prod.fst_add,Prod.snd_add] at l r
  have z := mul_le_mul_of_nonneg_left
    (show (P.1+Q.1)*p.χ ≤ 4*p.χ from
      mul_le_mul_of_nonneg_right (by linarith) p.chi.le) gap.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ gap <;>
    linarith only [l,r,z,(abs_lt.mp (e.1.trans_lt e.2)).1,(abs_lt.mp (e.1.trans_lt e.2)).2,
      mul_pos gap p.chi]

theorem retain (brn : Bool) (lx : G.Local x I) (ly : G.Local y J)
    (left : G.valid I → I.hi ≤ -G.g)
    (right : G.valid J → G.g ≤ J.lo)
    (hx : x.h P < 5) (hy : y.h Q < 5)
    (a : p.core P) (b : p.core Q) (f : |P.1 / (P+Q).1 - 1/2| < p.χ) :
    G.pass brn I J ∧ G.sector I J (P+Q) := by
  have hi := lx.grid P hx a
  have hj := ly.grid Q hy b
  have hp : G.pass brn I J := ⟨hi,hj,left hi,right hj⟩
  have h : 2 ≤ P.1+Q.1 := by linarith only [a.1,b.1,p.eta]
  have e := horizontal lx ly hp hx hy h
  have gap : 0 < J.lo-I.hi := by linarith only [left hi,right hj,G.pos]
  rw [Prod.fst_add,abs_lt] at f
  have sum : 0 < P.1+Q.1 := by linarith
  have low := mul_lt_mul_of_pos_left ((lt_div_iff₀ sum).mp
    (show 1/2-p.χ < P.1/(P.1+Q.1) by linarith only [f.1])) gap
  have high := mul_lt_mul_of_pos_left ((div_lt_iff₀ sum).mp
    (show P.1/(P.1+Q.1) < 1/2+p.χ by linarith only [f.2])) gap
  obtain ⟨lo,up⟩ := abs_lt.mp (e.1.trans_lt e.2)
  refine ⟨hp,?_⟩
  unfold sector
  rw [Prod.fst_add,Prod.snd_add]
  constructor <;> linarith only [low,high,lo,up,mul_pos (mul_pos gap sum) p.chi]

/-- Build a cut from its endpoint test, three fan pieces and support
bounds. Both geometric obligations of `Cut.star_gap` are discharged. -/
def cut (br : Bool) (A B : Prop) (lx : G.Local x I) (ly : G.Local y J)
    (ok : G.pass br I J → A ∧ B)
    (left : A → G.valid I → I.hi ≤ -G.g)
    (right : B → G.valid J → G.g ≤ J.lo)
    (w : R) (other : Fin 2 → R) (skip : ¬G.pass br I J → w = 0)
    (total : G.pass br I J → x.x*y.x = w + ∑ i, other i)
    (kept : G.pass br I J → d.on w (fun P => p.pair P ∧ ¬G.sector I J P) five)
    (drop : G.pass br I J → ∀ i, d.on (other i) (fun P => p.pair P ∧ G.sector I J P) five) :
    Cut G.g br (x.pick A) (y.pick B) where
  w := w
  pass := G.pass br I J
  sector := G.sector I J
  other := other
  skip := skip
  total pass := by simpa only [Packet.pick, ite_eq_left (ok pass).1, ite_eq_left (ok pass).2] using total pass
  kept := kept
  drop := drop
  pin := fun _ _ => pin (lx.pick A) (ly.pick B)
  retain _ _ hx hy := retain br (lx.pick A) (ly.pick B)
    (left (Packet.pick_light hx).1) (right (Packet.pick_light hy).1) hx hy

end Grid

/-! From the actual input mask to both lists of packets. -/

/-- The same taper is used to supply the bit and to split a packet. -/
def padding (K : ℝ) (P : Point) := K * max 0 (min (P.1-1) (2-P.1))

structure Mask (p : Profile) (K : ℝ) : Prop where
  pos : 0 < K
  below : K ≤ p.E
  height : 40 ≤ K*p.η

namespace Mask
variable {K : ℝ} (M : Mask p K)

def input (_M : Mask p K) (P : Point) := max 0 (min (p.line P) (padding K P))

theorem narrow {P : Point} (h : 0 < M.input P) : 1 < P.1 ∧ P.1 < 2 := by
  have v := (lt_min_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))).2
  have a := pos_of_mul_pos_right v M.pos.le
  obtain ⟨l,u⟩ := lt_min_iff.mp ((lt_max_iff.mp a).resolve_left (lt_irrefl _))
  exact ⟨by linarith,by linarith⟩

theorem small (P : Point) : M.input P ≤ 5 := by
  rcases le_or_gt (M.input P) 0 with low | h
  · exact low.trans (by norm_num)
  have w := M.narrow h
  exact max_le (by norm_num) ((min_le_left ..).trans
    ((p.upper _ w.1.le w.2.le).trans (by linarith [w.2])))

private theorem pay_min {a b f g s : ℝ} (ha : a ≤ s+f) (hb : b ≤ s+g) :
    min a b ≤ s + min f g := by
  rw [← min_add_add_left]
  exact min_le_min ha hb

theorem pay (P Q : Point) : M.input (P+Q) ≤ p.support P + M.input Q := by
  have hp := (abs_nonneg _).trans (p.hshift P)
  have h : K*|P.1| ≤ p.support P :=
    (mul_le_mul_of_nonneg_right M.below (abs_nonneg _)).trans (p.hpay P)
  have coat : padding K (P+Q) ≤ p.support P + padding K Q := by
    simp only [padding, Prod.fst_add, mul_max_of_nonneg _ _ M.pos.le, mul_zero,
      mul_min_of_nonneg _ _ M.pos.le]
    refine max_le (add_nonneg hp (le_max_left ..))
      ((pay_min ?_ ?_).trans (add_le_add le_rfl (le_max_right ..)))
    · linarith only [(mul_le_mul_of_nonneg_left (le_abs_self P.1) M.pos.le).trans h]
    · linarith only [(mul_le_mul_of_nonneg_left (neg_le_abs P.1) M.pos.le).trans h]
  exact max_le (add_nonneg hp (le_max_left ..))
    ((pay_min (p.pay_line P Q) coat).trans (add_le_add le_rfl (le_max_right ..)))


theorem permute (m : Movement d p Λ) {v : Λ → R} (h : ∀ j, d.read (v j) M.input) (i : Λ) :
    d.read (m.perm v i) M.input := by
  rw [m.matrix]
  refine Rules.sum (fun P => (M.small P).trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
  exact fun j => d.mul (m.held i j) (h j) M.pay

end Mask

namespace Rules
variable {f g h : Bound} {x y : R}

theorem from_sum (total : d.read (x+y) f) (hx : d.read x g) (hy : d.read y h)
    (cover : ∀ P, f P ≤ max (g P) (h P)) : d.read x f := by
  have e := d.sub (d.weaken total (g := fun P => min (f P) (h P)) (fun _ => min_le_left ..))
    (d.weaken hy (fun _ => min_le_right ..))
  rw [add_sub_cancel_right] at e
  refine d.weaken (d.join hx e) ?_
  intro P
  rcases le_max_iff.mp (cover P) with a|b
  · exact le_max_of_le_left a
  · exact le_max_of_le_right (le_min le_rfl b)

/-- At most one fan piece can have small support at a point. For a
fixed i, first subtract all other pieces on its small-support region.
Taking the maximum with the original holding handles the rest. -/
theorem from_fan {ι : Type*} [Fintype ι] {v : ι → R} {a : ι → Bound}
    (total : d.read (∑ j, v j) f) (held : ∀ j, d.read (v j) (a j))
    (separate : ∀ P i j, i ≠ j → f P ≤ max (a i P) (a j P))
    (small : ∀ P, f P ≤ 5) (i : ι) : d.read (v i) f := by
  classical
  let S : Region := fun P => a i P < f P
  have others : ∀ t : Finset ι, i ∉ t → d.on (∑ j ∈ t, v j) S f := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      rw [sum_empty]
      exact restrict d.zero fun P _ => (small P).trans (le_add_of_nonneg_right (abs_nonneg _))
    | @insert j t hj ih =>
      intro hn
      rw [sum_insert hj]
      rw [mem_insert, not_or] at hn
      exact d.add (restrict (held j) fun P hP =>
        (le_max_iff.mp (separate P i j hn.1)).resolve_left (not_le.mpr hP)) (ih hn.2)
  have rem := others (univ.erase i) (notMem_erase i _)
  rw [← add_sum_erase _ _ (mem_univ i)] at total
  refine from_sum total (held i) rem ?_
  intro P
  rcases le_or_gt (f P) (a i P) with h|h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (by rw [onRegion, ite_eq_left (show S P from h)])

end Rules

/-- Input to one fan, before propagating the mask. The fixed z's are
chosen jointly and `cut` is rule (iv) only for those indeterminates.
Disjointness is needed just where the input mask can be positive. -/
structure Raw (d : Rules R) (p : Profile) (K : ℝ) where
  n : ℕ
  v : Fin n → R
  z : Fin n → R
  h : Fin n → Bound
  nonneg : ∀ i P, 0 ≤ h i P
  held : ∀ i, d.read (v i) (h i)
  separate : ∀ P i j, i ≠ j → 1/2 < P.1 → 5 ≤ max (h i P) (h j P)
  cut : ∀ i, d.read (v i) (fun P => min (max (h i P) (p.line P)) (max (h i P) (padding K P))) →
    d.read (z i) (fun P => max (h i P) (p.line P)) ∧
    d.read (v i-z i) (fun P => max (h i P) (padding K P))

namespace Raw
variable {K : ℝ} (w : Raw d p K)

def val := ∑ i, w.v i

theorem transfer (M : Mask p K) (total : d.read w.val M.input) (i : Fin w.n) :
    d.read (w.v i) M.input := by
  refine Rules.from_fan total w.held ?_ M.small i
  intro P a b ab
  rcases le_or_gt (M.input P) 0 with h|h
  · exact h.trans ((w.nonneg a P).trans (le_max_left ..))
  · exact (M.small P).trans (w.separate P a b ab (by linarith only [(M.narrow h).1]))

def fan (M : Mask p K) (total : d.read w.val M.input) :
    Fan d p where
  n := w.n
  piece := fun i => packetOfSplit d p (w.v i) (w.z i) (w.h i) (padding K)
    (w.nonneg i)
    (by
      intro P h
      have a : p.η/8 ≤ max 0 (min (P.1-1) (2-P.1)) :=
        le_max_of_le_right (le_min (by linarith [h.1]) (by linarith [h.2]))
      exact (show 5 ≤ K*(p.η/8) by linarith only [M.height]).trans (mul_le_mul_of_nonneg_left a M.pos.le))
    (w.held i) (w.transfer M total i) (w.cut i)

end Raw

namespace Profile

/-- Φ is the positive part of the output mask with q = 2. -/
def output (p : Profile) (P : Point) : ℝ :=
  max 0 (min (p.base P) (min (2/p.η*(P.1-2*(1+p.η))) (2/p.η*(2*(2-p.η)-P.1))))

def added (p : Profile) (P : Point) := (1+p.σ)*p.output P


theorem output_pos {P : Point} (h : 0 < p.output P) :
    p.good P ∧ p.output P ≤ p.base P := by
  have v := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  obtain ⟨l,r⟩ := lt_min_iff.mp (lt_min_iff.mp v).2
  have nn := (div_pos (show 0 < (2:ℝ) by norm_num) p.eta).le
  have a := pos_of_mul_pos_right l nn
  have b := pos_of_mul_pos_right r nn
  exact ⟨⟨by linarith [p.eta],by linarith [p.eta]⟩,
    max_le (lt_min_iff.mp v).1.le (min_le_left ..)⟩

theorem output_strict (hs : 0 ≤ p.σ) {P : Point} (hi : 0 < p.output P) :
    p.added P ≤ p.strict P := by
  obtain ⟨inside,le⟩ := output_pos hi
  have a := mul_le_mul_of_nonneg_left (le.trans (base_le (good_pair inside))) hs
  unfold added strict
  rw [add_mul,one_mul]
  exact add_le_add le (a.trans (by rw [mul_comm]; exact p.gain))

theorem output_bound (p : Profile) (P : Point) : p.output P ≤ max P.1 0 := by
  rcases le_or_gt (p.output P) 0 with h | h
  · exact le_max_of_le_right h
  obtain ⟨g,e⟩ := output_pos h
  have t := pair_range (good_pair g)
  exact le_max_of_le_left (e.trans (by unfold base; linarith [p.upper _ t.1 t.2]))

theorem output_boost {P : Point} (h : p.boost P) : p.base P ≤ p.output P := by
  have le := base_le (boost_pair h)
  refine le_max_of_le_right (le_min le_rfl (le_min (le.trans ?_) (le.trans ?_)))
  · rw [div_mul_eq_mul_div, le_div_iff₀ p.eta]
    linarith [h.1.1]
  · rw [div_mul_eq_mul_div, le_div_iff₀ p.eta]
    linarith [h.1.2]

theorem added_boost {P : Point} (hs : 0 ≤ p.σ) (h : p.boost P) : p.improved P ≤ p.added P := by
  have t := mul_le_mul_of_nonneg_left (output_boost h) (show 0 ≤ 1+p.σ by linarith)
  unfold base at t
  unfold improved added
  linarith

end Profile


end
end UniformDigits.BinarySquare
