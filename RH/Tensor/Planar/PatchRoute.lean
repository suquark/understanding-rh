module

public import RH.Tensor.Planar.PatchUncross
public import RH.Tensor.Planar.PatchIntegerTree
import Mathlib.Tactic.Positivity

/-!
# Contract the intervals carrying no exposed arguments

For an interval U use a function H of its outgoing labels. When the
right child R has no exposed arguments, summing R into H leaves a
function of the left labels alone. Its bound multiplied by the
number of left choices stays below the original global bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.DirectTree

open Crossing
open scoped BigOperators
open Classical

variable {w s N d C : ℕ} {X : Space} {U L R : Slice}

structure Partition (U L R : Slice) : Prop where
  split : ∀ i, U i = (L i || R i)
  disj : ∀ i, L i = true → R i = false

theorem bands (a m b : ℕ) (ha : a ≤ m) (hb : m ≤ b) :
    Partition (band a b) (band a m) (band m b) := by
  constructor
  · intro i
    apply Bool.eq_iff_iff.mpr
    simp [band]
    omega
  · intro i
    simp [band]
    omega

abbrev Choices (z : X.el) (S : Slice) := {x : X.el // X.mix S x z = x}

theorem Sites.identity (h : Sites N X) (S : Slice) (z : X.el) :
    X.mix S z z = z := by
  refine h fun i _ f l => ?_
  rw [l]
  simp

def pivot (h : Sites N X) (S : Slice) (z : X.el) : Choices z S := ⟨z,Sites.identity h S z⟩

theorem Sites.full (h : Sites N X) (x z : X.el) : X.mix (band 0 N) x z = x := by
  refine h fun i hi f l => ?_
  rw [l]
  simp [band,hi]

theorem Sites.outside {z : X.el} (x : Choices z U) {i : ℕ}
    (f : X.el → Bool) (l : Local i f) (hi : U i = false) : f x.val = f z := by
  unfold Local at l
  simpa [l,hi] using (congrArg f x.property).symm

theorem Sites.separate (h : Sites N X) (p : Partition U L R) (z : X.el)
    (x : Choices z U) :
    X.mix L (X.mix L x.val z) z = X.mix L x.val z ∧
    X.mix R (X.mix L z x.val) z = X.mix L z x.val := by
  constructor
  · refine h fun i _ f l => ?_
    unfold Local at l
    simp only [l]
    split <;> rfl
  · refine h fun i _ f l => ?_
    unfold Local at l
    by_cases a : L i
    · simp [l, a, p.disj i a]
    by_cases b : R i
    · simp [l,b]
    have e := Sites.outside x f l (i:=i) (by simp [p.split,a,b])
    simp [l,a,b,e]

theorem Sites.combine (h : Sites N X) (p : Partition U L R) (z : X.el)
    (x : Choices z L) (y : Choices z R) :
    X.mix U (X.mix L x.val y.val) z = X.mix L x.val y.val ∧
    X.mix L y.val x.val = z := by
  constructor
  · refine h fun i _ f l => ?_
    unfold Local at l
    by_cases a : L i
    · simp [l,p.split,a]
    by_cases b : R i
    · simp [l,p.split,b]
    simp [l,a,b,Sites.outside y f l (by simpa using b),p.split]
  · refine h fun i _ f l => ?_
    unfold Local at l
    by_cases a : L i
    · simp [l,a,Sites.outside y f l (p.disj _ a)]
    simp [l,a,Sites.outside x f l (by simpa using a)]

def separate (h : Sites N X) (p : Partition U L R) (z : X.el) :
    Choices z U ≃ Choices z L × Choices z R where
  toFun x := (⟨_,(Sites.separate h p z x).1⟩, ⟨_,(Sites.separate h p z x).2⟩)
  invFun xy := ⟨_, (Sites.combine h p z xy.1 xy.2).1⟩
  left_inv x := Subtype.ext (X.mix_mix L x.val z)
  right_inv xy := by
    have b := (Sites.combine h p z xy.1 xy.2).2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simpa only [b] using X.mix_mix L xy.1.val xy.2.val
    · simpa only [b] using X.mix_mix L xy.2.val xy.1.val

variable (W : Web N X)

/-- Read the value at the endpoint belonging to the specified side. -/
def inside (S : Slice) (z : X.el) : W.Tag S := fun e =>
  if S e.val.src then (W.strand e.val).a z else (W.strand e.val).b z

def ok (S : Slice) (z : X.el) : Prop :=
  ∀ e, S e.src → S e.tgt → (W.strand e).Ok z

variable {W} {x y : X.el}

theorem same_a (h : inside W L x = inside W L y) (e : Edge N)
    (a : L e.src) (b : L e.tgt = false) :
    (W.strand e).a x = (W.strand e).a y := by
  have c : e.cuts L := by simp [Edge.cuts, a,b]
  simpa [inside, a, Web.d] using congrFun h ⟨e,c⟩

theorem same_b (h : inside W L x = inside W L y) (e : Edge N)
    (a : L e.src = false) (b : L e.tgt) :
    (W.strand e).b x = (W.strand e).b y := by
  have c : e.cuts L := by simp [Edge.cuts, a,b]
  simpa [inside, a, Web.d] using congrFun h ⟨e,c⟩

theorem outer (p : Partition U L R)
    (h : inside W L x = inside W L y) (r : inside W R x = inside W R y) :
    inside W U x = inside W U y := by
  funext v
  obtain ⟨e,c⟩ := v
  simp only [Edge.cuts, bne_iff_ne, p.split] at c
  simp only [inside, p.split, Web.d]
  by_cases he : (L e.src || R e.src) = true
  · rw [ite_eq_left he,ite_eq_left he]
    have hb : (L e.tgt || R e.tgt) = false := by
      rw [he] at c
      exact Bool.eq_false_iff.mpr (Ne.symm c)
    simp only [Bool.or_eq_false_iff] at hb
    rcases Bool.or_eq_true_iff.mp he with a|a
    · exact same_a h e a hb.1
    · exact same_a r e a hb.2
  · rw [ite_eq_right he,ite_eq_right he]
    have ha := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr he)
    have hb : (L e.tgt || R e.tgt) = true := by
      rw [Bool.eq_false_iff.mpr he] at c
      exact Bool.eq_true_of_not_eq_false (Ne.symm c)
    rcases Bool.or_eq_true_iff.mp hb with b|b
    · exact same_b h e ha.1 b
    · exact same_b r e ha.2 b

theorem inner (p : Partition U L R)
    (h : inside W L x = inside W L y) (r : inside W R x = inside W R y)
    (hl : ok W L x) (hr : ok W R x) (hy : ok W U y) : ok W U x := by
  intro e a b
  have eq := hy e a b
  rw [p.split, Bool.or_eq_true] at a b
  rcases a with a|a <;> rcases b with b|b
  · exact hl _ a b
  · have t : L e.tgt = false := Bool.eq_false_iff.mpr (by
      intro f; rw [p.disj _ f] at b; contradiction)
    exact (same_a h e a t).trans (eq.trans (same_b r e (p.disj _ a) b).symm)
  · have t : L e.src = false := Bool.eq_false_iff.mpr (by
      intro f; rw [p.disj _ f] at a; contradiction)
    exact (same_a r e a (p.disj _ b)).trans (eq.trans (same_b h e t b).symm)
  · exact hr _ a b

theorem depend (h : ∀ i, L i → ∀ {α : Type} (f : X.el → α), Local i f → f x = f y)
    (W : Web N X) : inside W L x = inside W L y ∧ (ok W L x ↔ ok W L y) := by
  constructor
  · funext z
    obtain ⟨e,c⟩ := z
    simp only [inside,Web.d]
    by_cases he : L e.src = true
    · rw [ite_eq_left he,ite_eq_left he]
      exact h _ he _ (W.strand e).la
    · rw [ite_eq_right he,ite_eq_right he]
      have b : L e.tgt = true := by simpa [Edge.cuts,he] using c
      exact h _ b _ (W.strand e).lb
  · unfold ok
    refine forall_congr' fun e => imp_congr_right fun he => imp_congr_right fun k => ?_
    rw [Strand.Ok, Strand.Ok, h _ he _ (W.strand e).la, h _ k _ (W.strand e).lb]

def Use (W : Web N X) (S : Slice) (H : W.Tag S → ℤ) (z : X.el) :=
  if ok W S z then H (inside W S z) else 0

def merge (W : Web N X) (U L R : Slice) (H : W.Tag U → ℤ) (a : W.Tag L) (b : W.Tag R) : ℤ :=
  if h : ∃ z, ok W L z ∧ ok W R z ∧ inside W L z = a ∧ inside W R z = b then
    Use W U H (Classical.choose h) else 0

theorem coherent (p : Partition U L R) (H : W.Tag U → ℤ)
    (hl : ok W L x) (hr : ok W R x) :
    merge W U L R H (inside W L x) (inside W R x) = Use W U H x := by
  have h : ∃ z, ok W L z ∧ ok W R z ∧ inside W L z = inside W L x ∧
      inside W R z = inside W R x := ⟨x,hl,hr,rfl,rfl⟩
  rw [merge, dite_eq_left h]
  obtain ⟨a,b,c,d⟩ := Classical.choose_spec h
  have eq : ok W U (Classical.choose h) ↔ ok W U x :=
    ⟨inner p c.symm d.symm hl hr,inner p c d a b⟩
  simp only [Use,eq,outer p c d]

variable {P : Polygon N w s} (z : P.All.el)

def state (S : Slice) (x : Bdy w s) (y : Choices z.2 S) : P.All.el :=
  ((terminal w s).mix S x z.1, y.val)

def wt (S : Slice) (x : Bdy w s) (y : Choices z.2 S) : ℤ :=
  P.g (state z S x y) * P.g z

def msg (S : Slice) (H : P.web.Tag S → ℤ) (x : Bdy w s) : ℤ :=
  ∑ y : Choices z.2 S, Use P.web S H (state z S x y) * wt z S x y

theorem msg_congr (H : P.web.Tag U → ℤ) (x x' : Bdy w s)
    (h : ∀ i : Fin s, U i.val → x i = x' i) :
    msg z U H x = msg z U H x' := by
  have e (y : Choices z.2 U) : state z U x y = state z U x' y := by
    refine Prod.ext ?_ rfl
    funext i
    change (if U i.val then x i else z.1 i) = if U i.val then x' i else z.1 i
    split
    · exact h i ‹_›
    · rfl
  simp only [msg, wt, e]

theorem state_left (t : Sites N P.Ω) (p : Partition U L R) (x : Bdy w s)
    (y : Choices z.2 U) :
    state z L x ((separate t p z.2) y).1 = P.All.mix L (state z U x y) z := by
  refine Prod.ext ?_ rfl
  funext i
  change (if L i.val then x i else z.1 i) =
    if L i.val then (if U i.val then x i else z.1 i) else z.1 i
  by_cases h : L i.val <;> simp [p.split, h]

theorem state_right (t : Sites N P.Ω) (p : Partition U L R) (x : Bdy w s)
    (y : Choices z.2 U) :
    state z R x ((separate t p z.2) y).2 = P.All.mix L z (state z U x y) := by
  refine Prod.ext ?_ rfl
  funext i
  change (if R i.val then x i else z.1 i) =
    if L i.val then z.1 i else (if U i.val then x i else z.1 i)
  by_cases h : L i.val
  · simp [p.disj i h, h]
  · simp [p.split, h]

theorem wt_mul (t : Sites N P.Ω) (p : Partition U L R) (hz : P.g z * P.g z = 1)
    (x : Bdy w s) (y : Choices z.2 U) :
    wt z R x ((separate t p z.2) y).2 * wt z L x ((separate t p z.2) y).1 = wt z U x y := by
  rw [mul_comm, wt, wt, wt, state_left, state_right, mul_mul_mul_comm, hz, mul_one, P.sep L]

theorem merge_apply {W : Web N X} (p : Partition U L R) (H : W.Tag U → ℤ)
    {x a b : X.el} (hl : inside W L a = inside W L x ∧ (ok W L a ↔ ok W L x))
    (hr : inside W R b = inside W R x ∧ (ok W R b ↔ ok W R x)) (u v : ℤ) :
    Use W L (fun l => Use W R (merge W U L R H l) b * v) a * u =
    Use W U H x * (v*u) := by
  have sub : ok W U x → ok W L x ∧ ok W R x := by
    intro h
    exact ⟨fun e m n => h e (by simp [p.split,m]) (by simp [p.split,n]),
      fun e m n => h e (by simp [p.split,m]) (by simp [p.split,n])⟩
  rw [Use,Use]
  simp only [hl.1,hr.1,hl.2,hr.2]
  by_cases l : ok W L x
  · by_cases r : ok W R x
    · simp [l,r,coherent p H l r,mul_assoc]
    have h : ¬ ok W U x := fun f => r (sub f).2
    simp [r,Use,h]
  have h : ¬ ok W U x := fun f => l (sub f).1
  simp [l,Use,h]

theorem msg_split (t : Sites N P.Ω) (p : Partition U L R)
    (hz : P.g z * P.g z = 1) (H : P.web.Tag U → ℤ) (x : Bdy w s) :
    msg z U H x = msg z L (fun l => msg z R (merge P.web U L R H l) x) x := by
  have pair (l : Choices z.2 L) :
      Use P.web L (fun a => msg z R (merge P.web U L R H a) x) (state z L x l) *
        wt z L x l =
      ∑ r : Choices z.2 R, Use P.web L (fun a =>
          Use P.web R (merge P.web U L R H a) (state z R x r) * wt z R x r)
        (state z L x l) * wt z L x l := by
    by_cases h : ok P.web L (state z L x l) <;> simp [Use,h,msg,Finset.sum_mul]
  conv => rhs; rw [msg]
  simp_rw [pair]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (separate t p z.2) _ _ fun y => ?_
  rw [← wt_mul z t p hz]
  symm
  apply merge_apply p H
  · apply depend
    intro i hi α f hf
    rw [state_left,hf,ite_eq_left hi]
  · apply depend
    intro i hi α f hf
    have hi' : ¬ L i := fun l => by rw [p.disj i l] at hi; contradiction
    rw [state_right,hf,ite_eq_right hi']


theorem msg_bound (h : P.Small C) (H : P.web.Tag U → ℤ) (x : Bdy w s)
    {B : ℤ} (hB : 0 ≤ B) (hH : ∀ a, |H a| ≤ B) :
    |msg z U H x| ≤ Fintype.card (Choices z.2 U) * B := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have b (y : Choices z.2 U) : |Use P.web U H (state z U x y) * wt z U x y| ≤ B := by
    have a : |wt z U x y| ≤ 1 := by
      rw [wt, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (h.weight z)).trans (h.weight _)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) a).trans ?_
    rw [Use]
    split
    · exact hH _
    · simpa
  simpa [nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun a _ => b a)

def mark {A : Type} (f : A → Label d) (i : Label d) (a : A) : ℤ :=
  if f a = i then 1 else 0

theorem collect (f : P.web.Tag U → Label d) (h : Label d → ℤ) (x : Bdy w s) :
    msg z U (fun a => h (f a)) x =
    ∑ i, h i * msg z U (mark f i) x := by
  simp only [msg, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases e : ok P.web U (state z U x y)
  · simp [Use,e,mark,ite_mul,mul_ite]
  · simp [Use,e]

theorem msg_fork (t : Sites N P.Ω) (p : Partition U L R)
    (hz : P.g z * P.g z = 1) (H : Label d → P.web.Tag U → ℤ)
    (f : P.web.Tag L → Label d) (g : P.web.Tag R → Label d)
    (G : Label d → Label d → Label d → ℤ)
    (hG : ∀ a b k, G (f a) (g b) k = merge P.web U L R (H k) a b) :
    (fun x k => msg z U (H k) x) =
      join (fun x i => msg z L (mark f i) x)
           (fun x j => msg z R (mark g j) x) G := by
  funext x k
  rw [msg_split z t p hz, join]
  simp_rw [← collect, hG]

theorem msg_top (t : Sites N P.Ω) (hs : s ≤ N) (hz : P.g z * P.g z = 1)
    (x : Bdy w s) :
    msg z (band 0 N) (fun _ => P.g z) x = P.eval x := by
  let S := band 0 N
  let E : Choices z.2 S ≃ P.Ω.el :=
    ⟨Subtype.val,fun y => ⟨y,Sites.full t y z.2⟩, fun y => rfl,fun y => rfl⟩
  have e (y : Choices z.2 S) : state z S x y = (x,E y) :=
    Prod.ext (Sites.full (X:=terminal w s) (N:=N)
      (Sites.family _ _ (fun i : Fin s => i.isLt.trans_le hs)) x z.1) rfl
  have cond (v : P.All.el) : ok P.web S v ↔ P.web.Ok v :=
    ⟨fun h a => h a (by simp [S,band,a.le.trans_lt a.lt]) (by simp [S,band,a.lt]),
      fun h a _ _ => h a⟩
  refine Fintype.sum_equiv E _ _ fun y => ?_
  change Use P.web S (fun _ => P.g z) (state z S x y) * wt z S x y = _
  rw [Use, wt, e]
  erw [cond (x,E y)]
  split
  · rw [mul_left_comm, hz, mul_one]
    rfl
  · simp

variable {k : ℕ}

theorem encode_cut (h : P.Small C) (hk : (N*N)*k ≤ w)
    {a b : ℕ} (hall : Allowed (P.web.Fat k) a b) :
    Nonempty (P.web.Tag (band a b) ↪ Label (65*w)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Web.card_tag, Fintype.card_fin]
  refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
  have := h.load a
  have := h.load b
  omega

theorem choices_le (h : P.Small C) (U : Slice) :
    (Fintype.card (Choices z.2 U) : ℤ)*1 ≤ 2^(w*C) := by
  rw [mul_one,mul_comm w]
  exact_mod_cast (Fintype.card_subtype_le _).trans h.card

theorem mark_le {A : Type} (f : A → Label d) (i : Label d) (a : A) :
    |mark f i a| ≤ 1 := by
  rw [mark]
  split <;> simp

theorem merge_le {H : P.web.Tag U → ℤ} {B : ℤ} (hB : 0 ≤ B)
    (h : ∀ t, |H t| ≤ B) (a : P.web.Tag L) (b : P.web.Tag R) :
    |merge P.web U L R H a b| ≤ B := by
  rw [merge]
  split
  · rw [Use]
    split
    · exact h _
    · simpa
  · simpa

theorem tree (h : P.Small C) (hsites : Sites N P.Ω)
    (hk : (N*N)*k ≤ w) (hplan : Noncrossing (P.web.Fat k))
    (hz : P.g z * P.g z = 1) :
    ∀ n a b : ℕ, a < s → a < b → b-a ≤ n → Allowed (P.web.Fat k) a b →
    ∀ (B : ℤ), 0 ≤ B → (Fintype.card (Choices z.2 (band a b)) : ℤ) * B ≤ 2^(w*C) →
    ∀ H : Label (65*w) → P.web.Tag (band a b) → ℤ, (∀ i t, |H i t| ≤ B) →
    Expanded C (interval s a b) (fun x i => msg z (band a b) (H i) x) := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b ha hab hlen hA B hB hsize H hH
    by_cases hspl : a+1 < b
    · obtain ⟨m,ham,hmb,hL,hR⟩ := hA.split hplan hspl
      have p := bands a m b ham.le hmb.le
      have left := ih a m ha ham (by omega) hL
      rw [interval_append ham.le hmb.le]
      by_cases hm : m < s
      · have right := ih m b hm hmb (by omega) hR
        obtain ⟨f⟩ := encode_cut h hk hL
        obtain ⟨g⟩ := encode_cut h hk hR
        let : Nonempty (P.web.Tag (band a m)) := ⟨inside _ _ z⟩
        let : Nonempty (P.web.Tag (band m b)) := ⟨inside _ _ z⟩
        let G i j k := merge P.web (band a b) (band a m) (band m b) (H k)
          (Function.invFun f i) (Function.invFun g j)
        have e : ∀ i j k, G (f i) (g j) k =
            merge P.web (band a b) (band a m) (band m b) (H k) i j := by
          simp [G, Function.leftInverse_invFun f.injective _,
            Function.leftInverse_invFun g.injective _]
        have l := left 1 (by decide) (choices_le z h _) (mark f) (mark_le _)
        have r := right 1 (by decide) (choices_le z h _) (mark g) (mark_le _)
        rw [msg_fork z hsites p hz H f g G e]
        refine fork l r G (fun i j k => (merge_le hB (hH k) _ _).trans ?_)
        have : Nonempty (Choices z.2 (band a b)) := ⟨pivot hsites _ _⟩
        have hc : 1 ≤ (Fintype.card (Choices z.2 (band a b)) : ℤ) :=
          by exact_mod_cast (Fintype.card_pos (α:=Choices z.2 (band a b)))
        exact (le_mul_of_one_le_left hB hc).trans hsize
      · have emp : interval s m b = [] := by
          apply List.length_eq_zero_iff.mp
          rw [interval, List.length_drop, List.length_take, List.length_ofFn]
          omega
        rw [emp, List.append_nil]
        let H' i l := msg z (band m b) (merge P.web (band a b) (band a m) (band m b) (H i) l) z.1
        have eq : (fun x i => msg z (band a b) (H i) x) =
            fun x i => msg z (band a m) (H' i) x := by
          funext x i
          rw [msg_split z hsites p hz]
          congr 1
          funext l
          exact msg_congr z _ _ _ fun i hi => by simp [band] at hi; omega
        rw [eq]
        refine left (Fintype.card (Choices z.2 (band m b))*B) (by positivity) ?_ H' ?_
        · rw [← mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod,
            ← Fintype.card_congr (separate hsites p z.2)]
          exact hsize
        · exact fun i l => msg_bound z h _ _ hB (merge_le hB (hH i) l)
    · have hone : (interval s a b).length = 1 := by
        rw [interval, List.length_drop, List.length_take, List.length_ofFn]
        omega
      obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp hone
      let g (t : Msg w) j := msg z (band a b) (H j) (fun _ => t)
      have eq : (fun x j => msg z (band a b) (H j) x) =
          fun x j => g (x i) j := by
        funext x j
        refine msg_congr z _ x (fun _ => x i) fun k hk => ?_
        have hk' : k ∈ interval s a b := (mem_interval _).mpr (by simpa [band] using hk)
        rw [hi,List.mem_singleton] at hk'
        rw [hk']
      rw [hi,eq]
      exact leaf i g (fun t j => (msg_bound z h _ (fun _ => t) hB (hH j)).trans hsize)


/-- For a terminal polygon, no complexity assumption on the crossing tables is
needed beyond the Cartesian positions, the original load and total size. -/
theorem terminal_exact (h : P.Small C)
    (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hplan : Noncrossing (P.web.Fat k)) (e : ℤ) :
    ∃ (I : Type) (_ : Fintype I) (T : I → Piece s),
    Fintype.card I ≤ (w*C+1)^(2*s-1) ∧
    (∀ i, (T i).small w (197*w)) ∧
    ∀ x, (2:ℝ)^e * (P.eval x : ℝ) = ∑ i, (T i).term x := by
  by_cases nz : ∃ z, P.g z ≠ 0
  · obtain ⟨p,hp⟩ := nz
    have hz : P.g p * P.g p = 1 := by
      have := abs_le.mp (h.weight p)
      rcases (show P.g p = 1 ∨ P.g p = -1 by omega) with h|h <;> simp [h]
    have hall : Allowed (P.web.Fat k) 0 N := by
      rintro i j ⟨e,rfl,rfl,_⟩
      have := e.lt
      omega
    have he : interval s 0 N = List.ofFn id := by
      rw [interval, List.drop_zero, List.take_of_length_le (by simpa)]
    have t := tree p h h.sites hk hplan hz N 0 N hs (by omega) (by omega)
      hall 1 (by decide) (choices_le p h _) (fun _ _ => P.g p) (fun _ _ => h.weight p)
    rw [he] at t
    obtain ⟨I,iI,T,hc,hT,heq⟩ := complete t (⟨0,by positivity⟩ : Label (65*w)) e
    refine ⟨I,iI,T,hc,?_,?_⟩
    · rw [show 197*w = 3*(65*w)+2*w by omega]
      exact hT
    · intro x
      specialize heq x
      rw [msg_top p h.sites hsN hz] at heq
      exact heq
  · push Not at nz
    exact ⟨Empty,inferInstance,Empty.elim,by simp,fun i => i.elim,
      fun x => by simp [Polygon.eval, fun y => nz (x,y)]⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.DirectTree
