module

public import RH.Digits.Labels.Certificates
public import RH.Digits.Arithmetic.Residue

/-!
A sum is split between two classes of cells. Each class has its own
cell support. Subtract the two totals in opposite orders. They
have the same lower residue, so their ordinary top digits differ by
exactly the sum of the top digits that still need to be read.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
open OAI.NumberTheory.Transcendence.Tensor DigitPrime

variable {E ι : Type} {V : View Plane E} [Fintype ι] {q : ℕ} [NeZero q]
local notation "G" j:arg => ZMod (q ^ (j : ℕ))

private def down (j : ℕ) : G (j+1) →+* G j :=
  ZMod.castHom (pow_dvd_pow q (Nat.le_succ _)) _

private def up (j : ℕ) (x : G j) : G (j+1) := x.val

private lemma split_sum [DecidableEq ι] (j : ℕ) (s : Finset ι) (x : ι → G (j+1)) (a b : G (j+1))
    (eq : ∑ i, x i = a+b) :
    ∑ i, highDigit j (x i) = highDigit j (b - ∑ i ∈ sᶜ, up j (down j (x i))) -
       highDigit j ((∑ i ∈ s, up j (down j (x i))) - a) := by
  let y := fun i => up j (down j (x i))
  have recover (i) : layer q j (highDigit j (x i)) = x i - y i := by
    rw [eq_sub_iff_add_eq,add_comm _ (y i)]
    exact join_digit (down j) _
  refine ((layer_decode (down j) _ _ _).mp ?_).2
  rw [map_sum,Finset.sum_congr rfl (fun i _ => recover i), Finset.sum_sub_distrib,eq,
    ← Finset.sum_add_sum_compl s y]
  dsimp [y]
  abel

section
variable [Fact q.Prime]
omit [NeZero q]

/-- Copy the top digit directly. The tuple consists of B, -A and the
negatives of the other top digits. Its sum is the chosen top digit. -/
private lemma upper [DecidableEq ι] {A B : E → ZMod q} {x : ι → E → ZMod q}
    {f g h : Plane → ℝ} {w : ι → Plane → ℝ}
    (hf : OnCell f) (hg : OnCell g) (cw : ∀ j, OnCell (w j))
    (ha : V.Knows q A f) (hb : V.Knows q B g) (hx : ∀ j, V.Knows q (x j) (w j))
    (eq : ∀ e, ∑ j, x j e = B e - A e) (i : ι)
    (room : ∀ P, h P ≤ w i P ∨ (h P ≤ min (f P) (g P) ∧ ∀ j, j ≠ i → h P ≤ w j P)) :
    V.Knows q (x i) h := by
  obtain ⟨F,rfl⟩ := hf
  obtain ⟨K,rfl⟩ := hg
  choose W hw using cw
  simp_rw [hw] at hx room
  let y : Option ι → E → ZMod q := fun u => u.elim B (fun j => if j = i then -A else -x j)
  let t : Option ι → Cell := fun u => u.elim K (fun j => if j = i then F else W j)
  refine (hx i).complete (y:=y) (t:=t) ?_ ?_ ?_
  · rintro (_|j)
    · exact hb
    · by_cases e : j = i
      · simp [t,y,e]; exact ha.map Neg.neg
      · simp [t,y,e]; exact (hx j).map Neg.neg
  · intro e
    have H := eq e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at H
    rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have u : ∑ j ∈ Finset.univ.erase i, y (some j) e =
        ∑ j ∈ Finset.univ.erase i, -(x j e) :=
      Finset.sum_congr rfl fun j hj => by simp [y,(Finset.mem_erase.mp hj).1]
    rw [u, Finset.sum_neg_distrib]
    change B e + (y (some i) e + _) = _
    simp only [y, Option.elim_some, ite_true, Pi.neg_apply]
    rw [sub_eq_add_neg] at H
    rw [← add_assoc, ← H, add_neg_cancel_right]
  · intro P
    rcases room P with own | ⟨both,others⟩
    · exact .inl own
    right
    rintro (_|j)
    · exact both.trans (min_le_right ..)
    · by_cases e : j = i
      · simpa [t,e] using both.trans (min_le_left ..)
      · simpa [t,e] using others j e

/-- Each summand has a separate holding profile w. An additional profile f
or g is obtained by recovering one coordinate at a time by subtraction. -/
theorem partition [DecidableEq ι] (s : Finset ι)
    {f g : Plane → ℝ} (hf : OnCell f) (hg : OnCell g)
    {w : ι → Plane → ℝ} (cw : ∀ i, OnCell (w i))
    (room : ∀ i P, (if i ∈ s then f else g) P ≤ w i P ∨
      ((if i ∈ s then f else g) P ≤ min (f P) (g P) ∧
        ∀ r, r ≠ i → (if i ∈ s then f else g) P ≤ w r P))
    {e : ℕ} {x : ι → E → G e} {a b : E → G e}
    (hx : ∀ i, V.Knows q (x i) (w i))
    (ha : V.Knows q a f) (hb : V.Knows q b g)
    (eq : ∑ i, x i = a+b) (i : ι) :
    V.Knows q (x i) (if i ∈ s then f else g) := by
  induction e generalizing i with
  | zero =>
    have : x i = 0 := by
      funext t
      have sub : Subsingleton (ZMod (q^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    rw [this]
    exact zero
  | succ e ih =>
    let y := fun j => down e ∘ x j
    have lo := fun j => (hx j).map (down e)
    have lowerEq : ∑ j, y j = down e ∘ a + down e ∘ b := by
      funext t
      have u := congrFun eq t
      rw [Finset.sum_apply,Pi.add_apply] at u
      simp only [y, Function.comp_apply,Pi.add_apply,Finset.sum_apply,← map_sum, u,map_add]
    have low (j) : V.Knows q (y j) (if j ∈ s then f else g) :=
      ih lo (ha.map (down e)) (hb.map (down e)) lowerEq j
    let Y := fun j => up e ∘ y j
    have left : V.Knows q (∑ j ∈ s, Y j) f := by
      refine sum fun j hj => ?_
      have l : V.Knows q (y j) f := by simpa [hj] using low j
      exact l.map (up e)
    have right : V.Knows q (∑ j ∈ sᶜ, Y j) g := by
      refine sum fun j hj => ?_
      have l : V.Knows q (y j) g := by simpa [Finset.mem_compl.mp hj] using low j
      exact l.map (up e)
    have digit := upper (h:=if i ∈ s then f else g) hf hg cw
      ((left.sub ha).map (highDigit e)) ((hb.sub right).map (highDigit e))
      (fun j => (hx j).map (highDigit e)) (fun t => by
        simp only [Pi.sub_apply, Function.comp_apply, Finset.sum_apply, Y, y]
        exact split_sum e s (fun j => x j t) _ _ (by simpa using congrFun eq t)) i (room i)
    have restore := ((low i).map (up e)).add (digit.map (layer q e))
    exact restore.congr fun t => by
      exact join_digit (down e) (x i t)

/-- With only one profile the only issue is that no two cells can
simultaneously fall short. -/
theorem split {h : Plane → ℝ} (hf : OnCell h) {w : ι → Plane → ℝ} (cw : ∀ i, OnCell (w i))
    {e : ℕ} {x : ι → E → G e} (hx : ∀ i, V.Knows q (x i) (w i))
    (total : V.Knows q (∑ i, x i) h)
    (room : ∀ i P, h P ≤ w i P ∨ ∀ j, j ≠ i → h P ≤ w j P) (i : ι) :
    V.Knows q (x i) h := by
  classical
  have r := partition (s := Finset.univ) hf hf
    cw (by simpa only [ite_self,min_self,le_refl,true_and] using room)
    hx total zero (add_zero _).symm i
  simpa only [ite_self] using r
end

end OAI.NumberTheory.ExtendedRiemannHypothesis.View.Knows
