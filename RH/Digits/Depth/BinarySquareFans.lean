import RH.Digits.Depth.BinarySquare

/-!
Two words suffice for the two selected products. First split πY.
The selected right packets give u. Both fans use the same ranks.
The second word is Y + π⁻¹u, split
with fresh choices after the first decomposition.
-/

namespace UniformDigits.BinarySquare

open Finset Profile
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R] {d : Rules R} {p : Profile}
variable {Λ : Type*} [Fintype Λ]

/-- Two column targets may replace the sums of formal parts. The missing
column on either side is their difference, with line depth everywhere
and depth five on the inner band. Its actual product is zero. -/
theorem Fan.as_product {g : ℝ} {br : Bool} (x y : Fan d p)
    (c : ∀ i j, Cut g br (x.piece i) (y.piece j)) {F U : R}
    (hF : d.read F p.line) (hU : d.read U p.line)
    (hx : d.on (x.val-F) p.inner five) (hy : d.on (y.val-U) p.inner five) :
    d.on (x.table y c - F*U) p.good p.strict := by
  have rest {z : Fan d p} {t : R} (h : d.on (z.val-t) p.inner five) :
      d.on (t-z.part) p.inner five := by
    have a := d.sub (Rules.narrow z.at_core (fun _ => inner_core)) h
    rwa [sub_sub_sub_cancel_left] at a
  rw [show x.table y c - F*U = (x.table y c - x.part*y.part) -
      ((F-x.part)*y.part + (U-y.part)*F) by ring]
  exact d.sub (Rules.narrow (x.read y c) (fun _ => good_pair))
    (d.add (error_product (d.sub hF x.at_line) (rest hx) y.at_line)
      (error_product (d.sub hU y.at_line) (rest hy) hF))

namespace Raw
variable {K : ℝ} (w : Raw d p K)

def portion (S : Fin w.n → Prop) := ∑ i, if S i then w.v i else 0

/-- At a point of small support the rank is on the same side of
the chosen ray as the point itself. -/
def Edge (S : Fin w.n → Prop) (t : ℝ) : Prop :=
  ∀ j (P : Point), 1/2 < P.1 → w.h j P < 5 →
    if S j then P.2 < t*P.1 else t*P.1 < P.2

theorem partition (S : Fin w.n → Prop) :
    w.val = w.portion S + w.portion (fun i => ¬S i) := by
  unfold val portion
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : S i <;> simp [h]

theorem pick_val (M : Mask p K)
    (total : d.read w.val M.input) (S : Fin w.n → Prop) :
    ((w.fan M total).pick S).val = w.portion S := by
  unfold Fan.val portion
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : S i
  · simp only [Fan.pick, Packet.pick, ite_eq_left hi]
    rfl
  · simp only [Fan.pick, Packet.pick, ite_eq_right hi]

theorem read_portion (M : Mask p K) (total : d.read w.val M.input) (S : Fin w.n → Prop) :
    d.read (w.portion S) M.input := by
  refine Rules.sum (fun P => (M.small P).trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
  intro i
  by_cases h : S i
  · rw [ite_eq_left h]
    exact w.transfer M total i
  · rw [ite_eq_right h]
    exact d.weaken d.zero fun P => (M.small P).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem outside {S : Fin w.n → Prop} {T : Region}
    (sep : ∀ j P, T P → S j → w.h j P < 5 → False) :
    d.on (w.portion S) T five := by
  refine Rules.sum_on (fun _ _ => le_rfl) ?_
  intro j
  by_cases h : S j
  · rw [ite_eq_left h]
    exact Rules.restrict (w.held j) fun P t => le_of_not_gt (sep j P t h)
  · rw [ite_eq_right h]
    exact Rules.restrict d.zero fun P _ => le_add_of_nonneg_right (abs_nonneg _)

variable {w} {S : Fin w.n → Prop} {t : ℝ}

theorem Edge.above (h : w.Edge S t) :
    d.on (w.portion S) (fun P => 1/2 < P.1 ∧ t*P.1 ≤ P.2) five := by
  refine w.outside ?_
  intro j P b e small
  exact (not_lt.mpr b.2) (by simpa only [ite_eq_left e] using h j P b.1 small)

theorem Edge.below (h : w.Edge S t) :
    d.on (w.portion (fun j => ¬S j)) (fun P => 1/2 < P.1 ∧ P.2 ≤ t*P.1) five := by
  refine w.outside ?_
  intro j P b e small
  exact (not_lt.mpr b.2) (by simpa only [ite_eq_right e] using h j P b.1 small)

/-- In units of g the two projections are 2r and 2(gs-r).
Their midpoint is gs. Wherever one reaches gs, both operands
on that side can be recovered before any multiplication. -/
theorem Edge.compare {g : ℝ} (h : w.Edge S (g/2)) {a b : R} (total : w.val = a + b)
    (ha : d.on a (fun P => p.core P ∧ g*P.1 ≤ 2*P.2) five)
    (hb : d.on b (fun P => p.core P ∧ g*P.1 ≤ 2*(g*P.1-P.2)) five) :
    d.on (a-w.portion S) p.core five ∧
    d.on (b-w.portion (fun j => ¬S j)) p.core five := by
  have hs : ∀ P, p.core P → 1/2 < P.1 := fun _ q => by linarith only [q.1,p.eta]
  have a1 := d.sub ha (Rules.narrow h.above (fun P hP =>
    ⟨hs P hP.1,by linarith only [hP.2]⟩))
  have b1 := d.sub (Rules.narrow h.below (fun P hP =>
    ⟨hs P hP.1,by linarith only [hP.2]⟩)) hb
  have e : a-w.portion S = w.portion (fun j => ¬S j)-b := by
    rw [w.partition S] at total
    linear_combination -total
  rw [← e] at b1
  have read : d.on (a-w.portion S) p.core five := by
    refine Rules.restrict (d.join a1 b1) ?_
    intro P hp
    have mid : g*P.1 ≤ 2*P.2 ∨ g*P.1 ≤ 2*(g*P.1-P.2) := by
      by_cases h : g*P.1 ≤ 2*P.2
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases mid with l|r
    · exact le_max_of_le_left (by rw [onRegion,ite_eq_left ⟨hp,l⟩])
    · exact le_max_of_le_right (by rw [onRegion,ite_eq_left ⟨hp,r⟩])
  refine ⟨read, ?_⟩
  have zero : d.on 0 p.core five :=
    Rules.restrict d.zero fun P _ => le_add_of_nonneg_right (abs_nonneg _)
  rw [e] at read
  simpa only [Rules.on,zero_sub,neg_sub] using d.sub zero read

end Raw

structure Sources (d : Rules R) (p : Profile) (Λ : Type*) [Fintype Λ] where
  G : Grid p
  K : ℝ
  M : Mask p K
  m : Movement d p Λ
  n : Movement d p Λ
  undo : ∀ v, m.perm (n.perm v) = v
  Y : Λ → R
  A : Λ → Raw d p K
  V : Λ → Raw d p K
  aL : ∀ i, Fin (A i).n → Prop
  vR : ∀ i, Fin (V i).n → Prop
  masked : ∀ i, d.read (Y i) M.input
  split : ∀ i, m.perm Y i = (A i).val
  positive : ∀ i, (V i).val = Y i + n.perm (fun j => (A j).portion (fun k => ¬aL j k)) i
  word : ∀ i, (Y i)^2 = Y i
  top : ∀ i, d.on (Y i) (fun P => p.core P ∧ G.g*P.1 ≤ 2*P.2) five
  aEdge : ∀ i t, -G.g ≤ t → t ≤ G.g → (A i).Edge (aL i) t
  vEdge : ∀ i, (V i).Edge (fun j => ¬vR i j) (G.g/2)

namespace Sources
variable (s : Sources d p Λ) (i : Λ)

def u (j : Λ) := (s.A j).portion (fun k => ¬s.aL j k)
def v := s.n.perm s.u

theorem permuted : d.read (s.m.perm s.Y i) s.M.input :=
  s.M.permute s.m s.masked i

theorem first_mask : d.read (s.A i).val s.M.input := by
  rw [← s.split]
  exact s.permuted i

theorem mask_u : d.read (s.u i) s.M.input :=
  (s.A i).read_portion s.M (s.first_mask i) _

theorem second_mask : d.read (s.V i).val s.M.input := by
  rw [s.positive]
  exact d.add (s.masked i) (s.M.permute s.n (v := s.u) s.mask_u i)

def negativeFan := (s.A i).fan s.M (s.first_mask i)
def positiveFan := (s.V i).fan s.M (s.second_mask i)
def yFan := (s.positiveFan i).pick (fun j => ¬s.vR i j)
def vFan := (s.positiveFan i).pick (s.vR i)
def aFan := (s.negativeFan i).pick (s.aL i)
def uFan := (s.negativeFan i).pick (fun k => ¬s.aL i k)

abbrev Positive := ∀ i a b, Cut s.G.g true ((s.yFan i).piece a) ((s.vFan i).piece b)
abbrev Negative := ∀ i a b, Cut s.G.g false ((s.aFan i).piece a) ((s.uFan i).piece b)

theorem u_val : (s.uFan i).val = s.u i := (s.A i).pick_val _ _ _

theorem low_part : d.on (s.u i)
    (fun P => 1/2 < P.1 ∧ P.2 ≤ s.G.g*P.1) five :=
  (s.aEdge i _ (neg_le_self s.G.pos.le) le_rfl).below

/-- If the projection at (2,-2/g) reaches the horizontal
coordinate, either the permutation has sufficient support or the
other summand still projects positively at that same point. -/
theorem inverse_low : d.on (s.v i)
    (fun P => p.core P ∧ s.G.g*P.1 ≤ 2*(s.G.g*P.1-P.2)) five := by
  refine s.n.shift (v := s.u) s.low_part (fun _ _ => le_rfl) ?_
    (fun P _ => le_add_of_nonneg_left ((abs_nonneg _).trans (p.hshift P))) i
  intro P Q light hi
  have he : 0 < p.E := by linarith only [p.large]
  have hq : 1/2 < Q.1 := by
    have h := hi.1.1
    rw [Prod.fst_add] at h
    linarith only [h,le_abs_self P.1,Profile.shifts light]
  refine ⟨hq,?_⟩
  have hx : 8 * |P.1| ≤ s.G.g := by
    apply le_of_mul_le_mul_left _ he
    linarith only [(p.hpay P).trans_lt light,s.G.pay]
  have hy : -8*P.2 ≤ s.G.g := by
    have h : p.E * (-4*P.2) < 5 :=
      (mul_le_mul_of_nonneg_left (le_max_right ..) he.le).trans_lt light
    apply le_of_mul_le_mul_left _ he
    linarith only [h,s.G.pay,s.G.pos]
  have small : 2*(s.G.g*P.1-P.2) < s.G.g := by
    linarith only [hy,hx,s.G.pos,mul_le_mul_of_nonneg_left (le_abs_self P.1) s.G.pos.le,
      mul_le_mul_of_nonneg_right s.G.smallg (abs_nonneg P.1)]
  have high : s.G.g ≤ 2*(s.G.g*(P+Q).1-(P+Q).2) :=
    (le_mul_of_one_le_right s.G.pos.le (by linarith only [hi.1.1,p.eta])).trans hi.2
  rw [Prod.fst_add,Prod.snd_add] at high
  linarith only [small,high]


/-- The two estimates use a single dividing line. The mathematical
left column may include the omitted packets since they are already
deep on the entire strip. -/
theorem recover_y : d.on (s.Y i - (s.yFan i).part) p.core five := by
  have a := (s.vEdge i).compare (s.positive i) (s.top i) (s.inverse_low i)
  have e : (s.yFan i).val = (s.V i).portion (fun j => ¬s.vR i j) :=
    (s.V i).pick_val _ _ _
  have h := (s.yFan i).at_core
  rw [e] at h
  simpa only [Rules.on,sub_add_sub_cancel] using d.add a.1 h

theorem recover_v : d.on (s.v i - (s.vFan i).part) p.core five := by
  have a := (s.vEdge i).compare (s.positive i) (s.top i) (s.inverse_low i)
  have b : d.on (s.v i - (s.V i).portion (s.vR i)) p.core five := by
    have pair := a.2
    rw [show (fun j => ¬¬s.vR i j) = s.vR i from funext fun _ => propext not_not] at pair
    exact pair
  have e : (s.vFan i).val = (s.V i).portion (s.vR i) :=
    (s.V i).pick_val _ _ _
  have h := (s.vFan i).at_core
  rw [e] at h
  simpa only [Rules.on,sub_add_sub_cancel] using d.add b h

theorem left_above : d.on (s.aFan i).val (fun P => p.inner P ∧ -s.G.g*P.1 ≤ P.2) five := by
  have e : (s.aFan i).val = (s.A i).portion (s.aL i) := (s.A i).pick_val _ _ _
  rw [e]
  exact Rules.narrow (s.aEdge i _ le_rfl (neg_le_self s.G.pos.le)).above
    (fun _ h => ⟨by linarith only [h.1.1,p.eta],h.2⟩)

theorem split_at : s.m.perm s.Y i = (s.aFan i).val + s.u i := by
  have e : (s.aFan i).val = (s.A i).portion (s.aL i) := (s.A i).pick_val _ _ _
  rw [s.split, e]
  exact (s.A i).partition _

theorem permuted_sq : (s.m.perm s.Y i)^2 = s.m.perm s.Y i := by
  have b := congrArg s.m.perm (show s.Y^2 = s.Y from funext s.word)
  rw [map_pow] at b
  exact congrFun b i

theorem baseline : d.read (s.m.perm s.Y i) (fun P => 2*s.M.input (half P)) := by
  have a := d.square (s.permuted i)
  rwa [s.permuted_sq] at a

end Sources

/-- Each of the two tables is applied to the very same formal packets
that carry the support bounds. -/
structure Scheme (d : Rules R) (p : Profile) (Λ : Type*) [Fintype Λ]
    extends Sources d p Λ where
  pos : toSources.Positive
  neg : toSources.Negative

def Sources.build (s : Sources d p Λ) (pos : s.Positive) (neg : s.Negative) :
    Scheme d p Λ := ⟨s,pos,neg⟩

namespace Scheme
variable (s : Scheme d p Λ) (i : Λ)

def b := s.m.perm s.Y i
def plus (j : Λ) := (s.yFan j).table (s.vFan j) (s.pos j)
def minus (j : Λ) := (s.aFan j).table (s.uFan j) (s.neg j)
def selected := s.m.perm s.plus i - s.minus i
def left := s.m.perm (fun j => (s.yFan j).part) i
def right := s.m.perm (fun j => (s.vFan j).part) i

/-- Use the positive formal columns for both tables. When the
negative columns are replaced by X-U and U the difference is U². -/
theorem paired : d.on (s.selected i-(s.right i)^2) p.good p.strict ∧
    d.on (s.u i-s.right i) p.inner five := by
  have l : d.read (s.left i) p.line := s.m.line (fun j => (s.yFan j).at_line) i
  have r : d.read (s.right i) p.line := s.m.line (fun j => (s.vFan j).at_line) i
  have mv {v f : Λ → R} (h : ∀ j, d.on (v j-f j) p.core five) :
      d.on (s.m.perm v i - s.m.perm f i) p.inner five := by
    have a := s.m.inner (v := v-f) h i
    rwa [map_sub,Pi.sub_apply] at a
  have x := mv s.recover_y
  have u := mv s.recover_v
  rw [s.split_at] at x
  unfold Sources.v at u
  rw [s.undo] at u
  have a : d.on ((s.aFan i).val - (s.left i-s.right i)) p.inner five := by
    unfold Rules.on
    convert d.sub x u using 1
    unfold left right
    ring
  have neg := (s.aFan i).as_product (s.uFan i) (s.neg i) (d.sub l r) r a (by rw [s.u_val]; exact u)
  have pos := s.m.good (v := s.plus - (fun j => (s.yFan j).part) * (fun j => (s.vFan j).part))
    (fun j => (s.yFan j).read (s.vFan j) (s.pos j)) i
  rw [map_sub,map_mul,Pi.sub_apply,Pi.mul_apply] at pos
  refine ⟨?_,u⟩
  unfold Rules.on
  convert d.sub pos neg using 1
  unfold selected minus left right
  ring

variable [CharP R 2]

/-- The first fan has no selected left packet above slope -g.
At half the argument b and the right column U agree to depth five.
In characteristic two U² - b is the square of U - b. -/
theorem difference :
    d.on (s.selected i-s.b i) (fun P => p.good P ∧ -s.G.g*P.1 ≤ P.2) p.strict := by
  obtain ⟨e,u⟩ := s.paired i
  have dif : d.on (s.b i-s.right i) (fun P => p.inner P ∧ -s.G.g*P.1 ≤ P.2) five := by
    rw [b,s.split_at,add_sub_assoc]
    exact d.add (s.left_above i) (Rules.narrow u (fun _ h => h.1))
  have sq : d.on ((s.b i-s.right i)^2) (fun P => p.good P ∧ -s.G.g*P.1 ≤ P.2) p.strict := by
    refine Rules.restrict (d.square dif) ?_
    intro P h
    have hi : p.inner (half P) ∧ -s.G.g*(half P).1 ≤ (half P).2 :=
      ⟨good_pair h.1,by simp only [half];linarith only [h.2]⟩
    rw [onRegion, ite_eq_left hi, five]
    exact (strict_le (good_pair h.1)).trans (by norm_num)
  have bit := CharTwo.add_sq (s.b i-s.right i) (s.right i)
  rw [sub_add_cancel,show (s.b i)^2 = s.b i from s.permuted_sq i] at bit
  unfold Rules.on
  convert d.sub (Rules.narrow e (fun _ h => h.1)) sq using 1
  conv_lhs => rw [bit]
  ring

end Scheme

end
end UniformDigits.BinarySquare
