module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Rep
public import RH.Digits.Corrections.Window.Definitions
public import RH.Digits.Corrections.Polynomial.Programs
public import RH.Digits.Corrections.Window.Slope

/-!
# Computing series coefficients

Here we extend the representability calculus to packed data — all coefficients of
a series up to a certain degree. Product of series costs two rounds: one to sum
over distinct terms, one for the binomial multiplicities. It is helpful to allow
an overall extra charge, since we need to compute the expression with a marked
extra slot.

The fast and slow factors are computed by two-sided corrections. Each step
doubles the range of known coefficients and adds seven rounds to the
expression budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series
open scoped Window.Sequence

/-- Charges associated to a multiset of slots. -/
def charge {B : ℕ} (s : Multiset (Letter B)) : Charge :=
  ⟨s.card, (s.map Letter.cost).sum, (s.map Letter.scaled).sum, False⟩

@[simp] lemma charge_deg {B : ℕ} (s : Multiset (Letter B)) :
    (charge s).deg = s.card := rfl

@[simp] lemma charge_zero (B : ℕ) : charge (0 : Multiset (Letter B)) = 0 := by
  ext <;> simp [charge]

lemma charge_add {B : ℕ} (s t : Multiset (Letter B)) :
    charge (s + t) = charge s + charge t := by
  ext <;> simp [charge]

/-- Series depending on letter inputs. -/
abbrev Family (p : Setup) := ∀ τ : Input p, Series (Letter p.B) (Matrix p.C p.C τ.R)

variable {p : Setup}

/-- Simultaneous guarantee for all coefficients up to degree `2*k`.
There is no requirement that `c` have positive degree. -/
def Packed (n : ℕ) (c : Charge) (f : Family p) (F : Programs p.C p.B) : Prop :=
  ∀ s : Multiset (Letter p.B), s.card ≤ 2 * p.k →
    Rep n (c + charge s) (fun τ => coeff s (f τ)) (F s)

namespace Packed

variable {c d : Charge} {n n' : ℕ} {f g : Family p} {F H : Programs p.C p.B}

lemma mono (hf : Packed n c f F) (h : n ≤ n') : Packed n' c f F :=
  fun _ hs => (hf _ hs).mono h

lemma const {x : Val p} {e : Program p.C p.B} (hx : Rep n c x e) :
    Packed n c (fun τ => const (x τ)) (Build.constant e) := by
  intro s _
  by_cases hs : s = 0
  · simpa [hs, Build.constant] using hx
  · simp [Build.constant, coeff_const, hs]
    exact Rep.zero

lemma expo : Packed (p := p) 1 0 (fun τ => expo τ.T) (Build.expo p.grid) := by
  have aux (l : List (Letter p.B)) :
      Rep (p := p) 1 (charge (l : Multiset (Letter p.B))) (fun τ => (l.map τ.T).prod)
        (Build.letters p.grid l) := by
    induction l with
    | nil =>
      simp only [Build.letters, Multiset.coe_nil, charge_zero, List.map_nil, List.prod_nil]
      exact Rep.one
    | cons a l ih =>
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, charge_add]
      simp only [Build.letters, List.map_cons, List.prod_cons]
      apply Rep.mul _ ih
      simpa [charge] using Rep.letter (p := p) a
  intro s _
  have hsort := Multiset.sort_eq s (fun a b => a ≤ b)
  have h (τ : Input p) : coeff s (Series.expo τ.T) = (s.sort.map τ.T).prod := by
    simpa only [hsort] using coeff_expo_list τ.commute (s.sort (· ≤ ·))
  simp_rw [h]
  simpa only [zero_add, Build.expo, hsort] using aux (s.sort (· ≤ ·))

lemma sub (hf : Packed n c f F) (hg : Packed n c g H) (hc : 0 < c.deg) :
    Packed (n + 1) c (f - g) (Build.diff F H) := by
  intro s hs
  simp only [Pi.sub_apply, map_sub]
  simp only [sub_eq_add_neg]
  exact Rep.add (by simp; omega) (hf s hs) (hg s hs).neg

lemma mul (hf : Packed n c f F) (hg : Packed n d g H) : Packed (n + 2) (c + d) (f * g) (Build.mul F H) := by
  intro s hs
  by_cases h : s = 0
  · subst s
    simp only [Pi.mul_apply, coeff_mul_empty, Build.mul, ↓reduceIte]
    apply Rep.mono (n := n) _ (by omega)
    simpa only [charge_zero, add_zero] using! (hf _ hs).mul (hg _ hs)
  have hpos : 0 < s.card := Multiset.card_pos.mpr h
  let pairs := s.antidiagonal
  have hcard : pairs.toFinset.card ≤ p.base :=
    calc
      _ ≤ (2 * p.k + 1) ^ Fintype.card (Letter p.B) := card_antidiagonal_le hs
      _ ≤ (2 * p.k + 1) ^ (2 * p.B + 4) :=
        Nat.pow_le_pow_right (by omega) (by rw [Letter.card]; omega)
      _ ≤ _ := le_max_right ..
  let term (ij : Multiset (Letter p.B) × Multiset (Letter p.B)) : Val p :=
    (fun τ => coeff ij.1 (f τ) * coeff ij.2 (g τ))
  have he : (fun τ => coeff s ((f * g) τ)) = ∑ ij ∈ pairs.toFinset, pairs.count ij • term ij := by
    funext τ
    rw [Pi.mul_apply, coeff_mul, Finset.sum_multiset_map_count, Finset.sum_apply]
    rfl
  rw [he]
  simp only [Build.mul, h, ↓reduceIte]
  apply Rep.sum (by simp only [Charge.add_deg, charge_deg]; omega) hcard
  rintro ⟨i, j⟩ hij
  have hsum : i + j = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp hij)
  apply Rep.nsmul
  · have hbound : i.card + j.card ≤ 2 * p.k := by rwa [← Multiset.card_add, hsum]
    rw [← hsum, charge_add, add_add_add_comm]
    exact (hf _ (by omega)).mul (hg _ (by omega))
  · calc
      _ ≤ pairs.card := Multiset.count_le_card _ _
      _ = 2 ^ s.card := Multiset.card_antidiagonal s
      _ ≤ p.base ^ (c + d + charge s).deg := by
        simp only [Charge.add_deg, charge_deg]
        have := p.base_ge
        gcongr <;> omega

lemma cut (hf : Packed n c f F) (hc : 0 < c.deg) (side : Side) (u : ℚ) (offset : ℕ) :
    Packed (n + 1) c (fun τ => cut side p.t u offset (f τ)) (Build.cut p.grid side u offset F) := by
  intro s hs
  simp only [coeff_cut]
  have eq : (fun i j => side.allows (u : ℝ) (s.card + offset) (p.t i - p.t j)) =
      (fun i j => Build.keep side u (s.card + offset) (p.grid.time i - p.grid.time j) = true) := by
    funext i j
    cases side <;> simp [Build.keep, Side.allows, ← p.grid_time] <;> norm_cast
  rw [eq]
  exact (hf _ hs).masked (by simp; omega) _

/-- Discard degree zero before applying the slope test. This avoids
summing two constant terms, which would not fit a degree-zero budget. -/
lemma correction (hf : Packed n 0 f F) (h : ∀ τ, coeff 0 (f τ) = 1) (side : Side) (u : ℚ) :
    Packed (n + 1) 0 (fun τ => 1 - Window.cut side p.t u 0 (f τ - 1))
      (Build.correction p.grid side u F) := by
  intro s hs
  by_cases hs0 : s = 0
  · simp [hs0, coeff_cut, h, Build.correction]
    exact Rep.one
  · simp only [map_sub, coeff_one, coeff_cut, ite_eq_right hs0, map_zero, sub_zero, zero_sub,
      Build.correction, Build.cut]
    have eq : (fun i j => side.allows (u : ℝ) (s.card + 0) (p.t i - p.t j)) =
        (fun i j => Build.keep side u (s.card + 0) (p.grid.time i - p.grid.time j) = true) := by
      funext i j
      cases side <;> simp [Build.keep, Side.allows, ← p.grid_time] <;> norm_cast
    rw [eq]
    exact ((hf _ hs).masked (by simp [Multiset.card_pos.mpr hs0]) _).neg

end Packed
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Power
open Series Formula Formula.Packed

variable (v : ℚ) (p : Setup)

private theorem build_pair (n : ℕ) :
    Packed (7*n+1) 0 (fun τ => (iterate p.t v τ.T n).1) (Build.refinePair p.grid v n).1 ∧
    Packed (7*n+1) 0 (fun τ => (iterate p.t v τ.T n).2) (Build.refinePair p.grid v n).2 := by
  induction n with
  | zero =>
    have h : Packed (p := p) 1 0 (fun τ => 1) (Build.constant Build.one) := by
      simpa only [Pi.one_apply, const_one] using
        (Packed.const (Rep.one (p := p) (n := 1)))
    exact ⟨h, h⟩
  | succ n ih =>
    let stage := Build.refinePair (B := p.B) p.grid v n
    let e := Build.mul (Build.mul stage.1 (Build.expo p.grid)) stage.2
    let E : Family p := fun τ => (iterate p.t v τ.T n).1 * Series.expo τ.T * (iterate p.t v τ.T n).2
    have he : Packed (7*n+5) 0 E e := by
      simpa only [add_zero] using!
        (ih.1.mul (Packed.expo.mono (by omega))).mul (ih.2.mono (by omega))
    have he0 (τ : Input p) : coeff 0 (E τ) = 1 := by simp [E, coeff_iterate_empty]
    rw [show 7*(n+1)+1 = 7*n+5+1+2 by omega]
    constructor
    · simpa only [add_zero] using! (he.correction he0 .fast v).mul (ih.1.mono (by omega))
    · simpa only [add_zero] using!
        (ih.2.mono (show 7*n+1 ≤ 7*n+5+1 by omega)).mul (he.correction he0 .slow v)

/-- The output agrees with both triangular recursions on every coefficient
used by the high digits. The two-sided computation does not require a
division, even when the coefficient ring has positive characteristic. -/
theorem triangular {n : ℕ} (hn : 2 * p.k < 2 ^ n) :
    Packed (7*n+1) 0 (fun τ => fast p.t v τ.T) (Build.factor p.grid v .fast n) ∧
    Packed (7*n+1) 0 (fun τ => slow p.t v τ.T) (Build.factor p.grid v .slow n) := by
  obtain ⟨hx, hy⟩ := build_pair v p n
  constructor
  · intro s hs
    simp_rw [← (coeff_iterate p.t v _ n s (hs.trans_lt hn)).1]
    exact hx s hs
  · intro s hs
    simp_rw [← (coeff_iterate p.t v _ n s (hs.trans_lt hn)).2]
    exact hy s hs


end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Power

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Packed
open Window Series
variable {p : Setup} {n : ℕ}

/-- Mark one pad. Its matrix retains exactly the entries with
displacement at least the lower edge of the window. -/
lemma insert (hn : 2 * p.k < 2 ^ n) (j : Fin p.B) :
    Packed (7 * n + 11) ⟨1, 0, 1, True⟩
      (fun τ => insertWindow p.t p.a p.b τ.T (.pad j)) (Build.insert p.grid n j) := by
  let shift : Charge := ⟨1, 0, 1, True⟩
  let l : Val p := fun τ => mask (fun r s => p.a ≤ p.t r - p.t s) (τ.T (.pad j))
  let pre := fun u => Build.mul (Build.factor (B := p.B) p.grid u .fast n) (Build.expo p.grid)
  let w := Build.mul (pre p.grid.lower) (Build.factor p.grid p.grid.upper .slow n)
  let marked := fun u => Build.cut p.grid .fast u 1
    (Build.mul (Build.mul (pre u) (Build.constant (Build.maskedPad p.grid j)))
      (Build.factor p.grid u .slow n))
  have hpre (u : ℚ) : Packed (7 * n + 3) 0
      (fun τ => fast p.t u τ.T * Series.expo τ.T) (pre u) := by
    simpa only [add_zero] using! (Window.Power.triangular u p hn).1.mul (expo.mono (by omega))
  have hw : Packed (7 * n + 5) 0 (fun τ => window p.t p.a p.b τ.T) w := by
    simpa only [add_zero, p.grid_lower, p.grid_upper] using!
      (hpre p.grid.lower).mul ((Window.Power.triangular p.grid.upper p hn).2.mono (by omega))
  have hm (u : ℚ) : Packed (7 * n + 8) shift
      (fun τ => mark p.t u τ.T (l τ)) (marked u) := by
    have hl : Rep 1 shift l (Build.maskedPad p.grid j) := Rep.masked_pad j
    have h := ((hpre u).mul ((const hl).mono (by omega))).mul
      ((Window.Power.triangular u p hn).2.mono (by omega))
    rw [add_zero, zero_add] at h
    exact h.cut Nat.zero_lt_one .fast u 1
  replace hw := hw.mono (show 7 * n + 5 ≤ 7 * n + 8 by omega)
  have h₁ := hw.mul (hm p.grid.upper)
  have h₂ := (hm p.grid.lower).mul hw
  rw [zero_add, p.grid_upper] at h₁
  rw [add_zero, p.grid_lower] at h₂
  exact h₁.sub h₂ Nat.zero_lt_one

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Packed
