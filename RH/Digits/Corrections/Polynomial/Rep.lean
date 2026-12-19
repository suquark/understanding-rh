module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Polynomial.Build
public import RH.Digits.Corrections.Polynomial.Params
public import RH.Digits.Corrections.Window.API

/-!
# Representability calculus for the correction formula

We shall use Newton doubling to compute window coefficients by small formulas.
Here `Rep n c x f` certifies the particular formula `f` computed from the grid.
Values `x` are matrices depending on letter inputs; the formula must work uniformly
over any ring in `Type` for the commuting matrices of the window test.

The budget includes a proxy `n` for number of rounds and charges `c` including degree `d`.
In the application `n` will be polylogarithmic in the multiplicity `m`. We arrange that

* one round can pay for any of: a sum (in positive degree; #terms within a fixed
  quasi-polynomial bound), an integer coefficient (of a size according to degree),
  or masking (in positive degree);
* **products are free** — charges add, but it costs no extra rounds.

Key to this last property is that both our bounds are extensive in the degree.
For `v = D^n` where `D` is that quasi-polynomial bound, we require
`leaves ≤ v*d` and `mass ≤ v^d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

/-- An instance of the formula construction. -/
structure Setup extends Params where
  C : Type
  [finite : Fintype C]
  [dec : DecidableEq C]
  t : C → ℝ
  grid : Grid C
  distinct : grid.cells.Nodup
  all_cells (i : C) : i ∈ grid.cells
  grid_time (i : C) : (grid.time i : ℝ) = t i
  grid_lower : (grid.lower : ℝ) = toParams.a
  grid_upper : (grid.upper : ℝ) = toParams.b
  cells : (Fintype.card C : ℝ) ≤ Real.exp ((B : ℝ) ^ 4)
  span (i j : C) : t i - t j ≤ 4 / q

attribute [instance] Setup.finite Setup.dec

/-- Base of the quasi-polynomial bounds. Covers `100`, the number of blocks,
and `(2k+1)^(number of letters)` for the number of submultisets that can
participate in a single convolution coefficient. -/
def Setup.base (p : Setup) : ℕ :=
  max (max 100 (Fintype.card p.C ^ 2)) ((2 * p.k + 1) ^ (2 * p.B + 4))

lemma Setup.base_ge (p : Setup) : 100 ≤ p.base :=
  le_trans (le_max_left ..) (le_max_left ..)

lemma Setup.base_pos (p : Setup) : 0 < p.base := by
  have := p.base_ge
  omega

lemma Setup.blocks_le_base (p : Setup) : Fintype.card p.C ^ 2 ≤ p.base :=
  le_trans (le_max_right ..) (le_max_left ..)

/-- An assignment of letter matrices. -/
structure Input (p : Setup) where
  R : Type
  [ring : Ring R]
  T : Letter p.B → Matrix p.C p.C R
  commute (i j) : Commute (T i) (T j)

attribute [instance] Input.ring

/-- Families of matrices on inputs. -/
abbrev Val (p : Setup) := ∀ τ : Input p, Matrix p.C p.C τ.R

/-- Certification predicate for blocks. -/
def Mark {p : Setup} (i j : p.C) (l : Letter p.B) : Prop :=
  l.isPad ∧ p.a ≤ p.t i - p.t j

/-- Charges that add under multiplication. The last component indicates
a force *requirement*, the others are for sizes. -/
@[ext]
structure Charge where
  deg : ℕ
  low : ℕ
  scaled : ℕ
  force : Prop

namespace Charge

instance : Zero Charge := ⟨⟨0, 0, 0, False⟩⟩

instance : Add Charge := ⟨fun x y =>
  ⟨x.deg + y.deg, x.low + y.low, x.scaled + y.scaled, x.force ∨ y.force⟩⟩

@[simp] lemma zero_deg : (0 : Charge).deg = 0 := rfl
@[simp] lemma zero_low : (0 : Charge).low = 0 := rfl
@[simp] lemma zero_scaled : (0 : Charge).scaled = 0 := rfl
@[simp] lemma zero_force : ¬ (0 : Charge).force := not_false

@[simp] lemma add_deg (x y : Charge) : (x + y).deg = x.deg + y.deg := rfl
@[simp] lemma add_low (x y : Charge) : (x + y).low = x.low + y.low := rfl
@[simp] lemma add_scaled (x y : Charge) : (x + y).scaled = x.scaled + y.scaled := rfl
@[simp] lemma add_force (x y : Charge) : (x + y).force ↔ x.force ∨ y.force := .rfl

instance : AddCommMonoid Charge where
  nsmul := nsmulRec
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [add_assoc, or_assoc]
  add_comm _ _ := by ext <;> simp [add_comm, or_comm]

end Charge

variable {p : Setup}

/-- Certificate of representability, using an arbitrary capacity `v`
for convenience with adding formulas. -/
structure Cert (v : ℕ) (c : Charge) (x : Val p) (f : Expr p.C (Letter p.B)) : Prop where
  deg : f.deg (fun _ => 1) ≤ c.deg
  cost : f.deg Letter.cost ≤ c.low
  homogeneous : f.Homogeneous Letter.scaled c.scaled
  forces : c.force → f.Forces Mark
  leaves : f.leaves ≤ v * c.deg
  mass : f.mass ≤ v ^ c.deg
  eq (τ : Input p) : f.eval τ.T = x τ

/-- Representability in `n` rounds. -/
abbrev Rep (n : ℕ) (c : Charge) (x : Val p) (f : Program p.C p.B) :=
  Cert (p.base ^ n) c x f

namespace Rep

variable {n : ℕ} {c d : Charge} {x y : Val p} {f g : Program p.C p.B}

lemma weaken (h : Rep n c x f) (hdeg : c.deg ≤ d.deg) (hlow : c.low ≤ d.low)
    (hscaled : c.scaled = d.scaled) (hforce : d.force → c.force) : Rep n d x f := by
  have hp : 1 ≤ p.base ^ n := one_le_pow₀ p.base_pos
  have hf := h
  exact {
    deg := hf.deg.trans hdeg
    cost := hf.cost.trans hlow
    homogeneous := hscaled ▸ hf.homogeneous
    forces := fun hd => hf.forces (hforce hd)
    leaves := hf.leaves.trans (Nat.mul_le_mul_left _ hdeg)
    mass := hf.mass.trans (pow_le_pow_right₀ hp hdeg)
    eq := hf.eq
  }

private lemma increase {v w : ℕ} {f : Expr p.C (Letter p.B)}
    (h : Cert v c x f) (hle : v ≤ w) : Cert w c x f :=
  { h with
    leaves := h.leaves.trans (Nat.mul_le_mul_right _ hle)
    mass := h.mass.trans (Nat.pow_le_pow_left hle _) }

lemma mono {n' : ℕ} (h : Rep n c x f) (hle : n ≤ n') : Rep n' c x f :=
  increase h (pow_le_pow_right₀ p.base_pos hle)

lemma zero : Rep n c (0 : Val p) Build.zero := by
  unfold Build.zero
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inl rfl
  · exact fun _ => rfl
  · exact Nat.zero_le _
  · exact one_le_pow₀ (one_le_pow₀ p.base_pos)
  · simp [Expr.eval]

private lemma add_cert {v w : ℕ} {f g : Expr p.C (Letter p.B)}
    (hf : Cert v c x f) (hg : Cert w c y g) (hc : 0 < c.deg) :
    Cert (v + w) c (x + y) (f.add g) where
  deg := max_le hf.deg hg.deg
  cost := max_le hf.cost hg.cost
  homogeneous := And.intro hf.homogeneous hg.homogeneous
  forces h := And.intro (hf.forces h) (hg.forces h)
  leaves := by
    rw [add_mul]
    exact add_le_add hf.leaves hg.leaves
  mass := (add_le_add hf.mass hg.mass).trans (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hc.ne')
  eq τ := by rw [Pi.add_apply, Expr.eval, hf.eq, hg.eq]

/-- A nonempty list needs no extra zero. Each summand pays for its
own leaves and its own coefficient mass. -/
private lemma fold_nonempty {ι : Type} {l : List ι} {u : ι → Val p}
    {f : ι → Program p.C p.B} (hc : 0 < c.deg) (hl : l ≠ [])
    (hu : ∀ i ∈ l, Rep n c (u i) (f i)) :
    Cert (p.base ^ n * l.length) c (l.map u).sum (Build.fold f l) := by
  induction l with
  | nil => contradiction
  | cons i xs ih =>
    cases xs with
    | nil => simpa [Build.fold] using hu i (by simp)
    | cons a ys =>
      have h := ih (by simp) (fun j hj => hu j (List.mem_cons_of_mem _ hj))
      rw [List.length_cons, mul_add, mul_one, add_comm _ (p.base ^ n),
          List.map_cons, List.sum_cons, Build.fold]
      exact add_cert (hu i (by simp)) h hc

lemma over_list {ι : Type} [DecidableEq ι] {s : Finset ι} (l : List ι)
    (hl : l.Nodup) (he : l.toFinset = s) {u : ι → Val p} {f : ι → Program p.C p.B}
    (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i) (f i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) (Build.fold f l) := by
  subst s
  rw [List.sum_toFinset _ hl]
  by_cases h : l = []
  · subst l
    simp only [List.map_nil, List.sum_nil, Build.fold]
    exact zero
  apply increase (fold_nonempty hc h (fun i hi => hu i (List.mem_toFinset.mpr hi)))
  rw [pow_succ]
  rw [List.toFinset_card_of_nodup hl] at hs
  exact Nat.mul_le_mul_left _ hs

/-- A finite sum is compiled in the specified linear order. -/
lemma sum {ι : Type} [LinearOrder ι] {s : Finset ι} {u : ι → Val p}
    {f : ι → Program p.C p.B} (hc : 0 < c.deg) (hs : s.card ≤ p.base)
    (hu : ∀ i ∈ s, Rep n c (u i) (f i)) :
    Rep (n + 1) c (∑ i ∈ s, u i) (Build.sum s f) :=
  over_list _ (s.sort_nodup _) (s.sort_toFinset _) hc hs hu

lemma add (hc : 0 < c.deg) (hx : Rep n c x f) (hy : Rep n c y g) :
    Rep (n + 1) c (x + y) (.add f g) := by
  refine increase (add_cert hx hy hc) ?_
  rw [← mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ (by have := p.base_ge; omega)

open Expr

/-- Products are free; both budgets scale by degree as required. -/
lemma mul (hx : Rep n c x f) (hy : Rep n d y g) :
    Rep n (c + d) (x * y) (.mul f g) := by
  have hf := hx
  have hg := hy
  constructor
  · exact add_le_add hf.deg hg.deg
  · exact add_le_add hf.cost hg.cost
  · exact ⟨_, _, rfl, hf.homogeneous, hg.homogeneous⟩
  · exact Or.imp hf.forces hg.forces
  · rw [Charge.add_deg, mul_add]
    exact add_le_add hf.leaves hg.leaves
  · rw [Charge.add_deg, pow_add]
    exact Nat.mul_le_mul hf.mass hg.mass
  · intro τ
    rw [Pi.mul_apply, eval, hf.eq, hg.eq]

lemma diag (z : ℤ) (hz : z.natAbs ≤ 1) (b : p.C → Bool) :
    Rep (p := p) n 0 (fun τ => Matrix.diagonal fun i => if b i then (z : τ.R) else 0) (.diag z b) := by
  constructor
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Or.inr rfl
  · exact False.elim
  · exact Nat.zero_le _
  · simpa [mass] using hz
  · intro τ
    simp [eval]

lemma one : Rep n 0 (1 : Val p) Build.one := by
  convert diag (p := p) (n := n) 1 le_rfl (fun _ => true) using 1 <;> try rfl
  funext τ
  simp

lemma neg (hx : Rep n c x f) : Rep n c (-x) (Build.scale (-1) f) := by
  have h : Rep n 0 (-1 : Val p) (.diag (-1) (fun _ => true)) := by
    convert diag (p := p) (n := n) (-1) le_rfl (fun _ => true) using 1
    funext τ
    ext i j
    by_cases h : i = j <;> simp [h]
  simpa [Build.scale] using h.mul hx

/-- Pay a round for an integer coefficient, with allowance according to degree. -/
lemma zsmul (hx : Rep n c x f) (z : ℤ) (hz : z.natAbs ≤ p.base ^ c.deg) :
    Rep (n + 1) c (z • x) (Build.scale z f) := by
  let a : Expr p.C (Letter p.B) := .diag z (fun _ => true)
  have ha : a.mass ≤ p.base ^ c.deg := max_le (one_le_pow₀ p.base_pos) hz
  have hf := hx
  change Cert _ _ _ (a.mul f)
  constructor
  · simpa [Expr.deg, a] using hf.deg
  · simpa [Expr.deg, a] using hf.cost
  · exact ⟨0, _, zero_add _, Or.inr rfl, hf.homogeneous⟩
  · exact fun h => Or.inr (hf.forces h)
  · simpa [Expr.leaves, a] using
      hf.leaves.trans (Nat.mul_le_mul_right _ (pow_le_pow_right₀ p.base_pos (Nat.le_succ n)))
  · rw [pow_succ', mul_pow]
    exact Nat.mul_le_mul ha hf.mass
  · intro τ
    have hae : a.eval τ.T = z • 1 := by
      ext i j
      by_cases h : i = j <;> simp [a, eval, h]
    rw [Pi.smul_apply, Expr.eval, hae, smul_mul_assoc, one_mul, hf.eq]

lemma nsmul (hx : Rep n c x f) (k : ℕ) (hk : k ≤ p.base ^ c.deg) :
    Rep (n + 1) c (k • x) (Build.scale k f) := by
  simpa using hx.zsmul k hk

private lemma blocks (hc : 0 < c.deg) (keep : p.C → p.C → Bool)
    {f : p.C → p.C → Program p.C p.B}
    (h : ∀ i j, keep i j = true → Rep n c (fun τ => Matrix.single i j (x τ i j)) (f i j)) :
    Rep (n + 1) c (fun τ => mask (fun i j => keep i j) (x τ)) (Build.blocks p.grid keep f) := by
  let y := fun τ => mask (fun i j => keep i j) (x τ)
  have he : y = ∑ ij : p.C × p.C, fun τ => Matrix.single ij.1 ij.2 (y τ ij.1 ij.2) := by
    funext τ
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single _
  have hl : (p.grid.cells.product p.grid.cells).toFinset = Finset.univ := by
    ext ⟨i,j⟩
    simp [p.all_cells]
  change Rep _ _ y _
  rw [he]
  refine over_list _ (p.distinct.product p.distinct) hl hc
    (by simpa [pow_two] using p.blocks_le_base) ?_
  rintro ⟨i,j⟩ _
  by_cases hp : keep i j
  · simpa [y,mask_apply,hp] using h i j hp
  · simp only [y,mask_apply,hp, Bool.false_eq_true, ↓reduceIte, Matrix.single_zero]
    exact zero

lemma pin (i : p.C) : Rep (p:=p) n 0 (fun _ => Matrix.single i i 1) (Build.pin i) := by
  convert diag (p := p) (n := n) 1 le_rfl (fun j => decide (i = j)) using 1 <;> try rfl
  funext τ
  ext r s
  simp [Matrix.single_apply, Matrix.diagonal_apply]
  grind

lemma masked (hx : Rep n c x f) (hc : 0 < c.deg) (keep : p.C → p.C → Bool) :
    Rep (n + 1) c (fun τ => mask (fun i j => keep i j) (x τ))
      (Build.restrict p.grid keep f) := by
  apply blocks hc
  intro i j _
  convert ((pin i).mul hx).mul (pin j) using 1
  · simp
  · funext τ
    simp

private lemma block (i j : p.C) (l : Letter p.B) (P : Prop) (h : P → Mark i j l) :
    Rep (p := p) 0 ⟨1, l.cost, l.scaled, P⟩
      (fun τ => Matrix.single i j (τ.T l i j)) (.block i j l) := by
  constructor
  · exact le_rfl
  · exact le_rfl
  · rfl
  · exact h
  · simp [Expr.leaves]
  · simp [mass]
  · simp [Expr.eval]

lemma letter (l : Letter p.B) :
    Rep (p := p) 1 ⟨1, l.cost, l.scaled, False⟩ (fun τ => τ.T l) (Build.letter p.grid l) := by
  have hh := blocks (p := p) (x := fun τ => τ.T l) Nat.zero_lt_one (fun _ _ => true)
    (f := fun i j => .block i j l) (fun i j _ => block i j l False False.elim)
  convert hh using 1 <;> try rfl
  funext τ
  ext i j
  simp [mask_apply]

/-- Every surviving pad block travels by at least the lower threshold. -/
lemma masked_pad (j : Fin p.B) :
    Rep (p := p) 1 ⟨1, 0, 1, True⟩
      (fun τ => mask (fun i j => p.a ≤ p.t i - p.t j) (τ.T (.pad j))) (Build.maskedPad p.grid j) := by
  have he : (fun i j => p.a ≤ p.t i - p.t j) =
      (fun i j => decide (p.grid.lower ≤ p.grid.time i - p.grid.time j) = true) := by
    funext i j
    simp only [decide_eq_true_eq, ← p.grid_lower, ← p.grid_time, ← Rat.cast_sub, Rat.cast_le]
  rw [he]
  apply blocks (x := fun τ : Input p => τ.T (.pad j)) Nat.zero_lt_one
  intro i i' hi
  exact block i i' (.pad j) True fun _ => ⟨⟨j,rfl⟩, by exact Eq.mp (congrFun (congrFun he.symm i) i') hi⟩

end Rep

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
