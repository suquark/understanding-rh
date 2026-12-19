module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.LocalBox
public import RH.Tensor.Planar.PatchStraighten

/-! # A test row over the coefficient field is one four-terminal integer contraction

Join parallel binary wires by grouping their indices into a single label.
Each local rule then reads exactly its external label and two incident labels.
All four tables have entries in {0,1}. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

open Tensor Diagonal Crossing
open scoped Classical Pointwise

abbrev S := Fin 4
variable (K : Type) [Field K]

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge K a b (Label w)).prod (Raw.edge K c d (Label w))
abbrev cross := pair K 0 2 1 3
abbrev horiz := pair K 0 1 2 3
abbrev vert := pair K 0 3 2 1
abbrev source (k l) := (horiz K k).prod (vert K l)
abbrev I (n : ℕ) := (Label n × Label n) × (Label n × Label n)
def stock : Set (Obj K S) := {(horiz K 1).obj, (vert K 1).obj}

lemma pair_pow {a b c d w} : (pair K a b c d 1).obj ^ w = (pair K a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w := Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv K _ _ e]

variable {n k l : ℕ}

variable {K}

lemma source_of {x : Obj K S} (h : x ∈ (stock K)^n) :
    ∃ k l : ℕ, k+l=n ∧ (source K k l).obj = x := by
  have form (a b) : (source K a b).obj = (horiz K 1).obj^a * (vert K 1).obj^b := by
    rw [source, Raw.prod_obj, pair_pow, pair_pow]
  simp only [form]
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    exact ⟨0,0,rfl,by simp [h]⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    obtain ⟨k,l,rfl,rfl⟩ := ih hy
    rcases hz with (rfl|hz)
    · exact ⟨k+1,l,by omega,by rw [pow_succ]; ac_rfl⟩
    · obtain rfl : z = (vert K 1).obj := hz
      exact ⟨k,l+1,by omega,by rw [pow_succ]; ac_rfl⟩

/-- Give unused corners the constant 1 and put the scalar at corner 0. -/
lemma corners {X : Type} {L : Layout S X} {f : X → ℤ} (h : LocalBits L f) :
    ∃ g : S → X → ℤ, (∀ i, L.At i (g i)) ∧ (∀ i x, |g i x| ≤ 1) ∧
      ∀ x, f x = ∏ i, g i x := by
  obtain ⟨s,b,a,ha,e⟩ := h
  let g (i : S) (x : X) := if i ∈ s then bitZ (a i x) else 1
  refine ⟨fun i x => (if i = 0 then bitZ b else 1) * g i x, ?_, ?_, ?_⟩
  · intro i x y rel
    simp only [g,ha i x y rel]
  · intro i x
    simp only [g,bitZ]
    split_ifs <;> norm_num
  · intro x
    have eq : (∏ i, g i x) = ∏ i ∈ s, bitZ (a i x) := by
      simp [g]
    rw [e,Finset.prod_mul_distrib,eq]
    simp

abbrev diag (i j : Label k) (a b : Label l) :=
  (((i,i),(j,j)),((b,b),(a,a)))
abbrev same (x : Label n) : I n := ((x,x),(x,x))

lemma diag_sum (g : (source K k l).X → K) :
    ∑ y, (source K k l).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ K y.1.1 * wire _ K y.1.2 *
    (wire _ K y.2.1 * wire _ K y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

abbrev row (t : Term n) (x : I n) : ℤ :=
  t.contract x.1.1 x.2.1 x.1.2 x.2.2

lemma word_row (w : I n → K)
    (hw : (Raw.of (cross K n).lay w).obj ∈ images (stock K) n) :
    ∃ t : Term n, Patch.EntryBits t 0 ∧ ∀ i, (row t i : K) = w i := by
  obtain ⟨r,s,hr,hs,g⟩ := hw
  obtain ⟨k,l,e,u⟩ := source_of hr
  obtain ⟨f,p,b,v⟩ := g.reindex u hs.symm
  obtain ⟨m,loc,bd,eq⟩ := corners (LocalBits.of_pure p b)
  let T (s : S) : Table n k l := fun x i a => m s (diag i i a a, same x)
  refine ⟨⟨k,l,e.le,T 0,T 1,T 2,T 3,0⟩, ?_, ?_⟩
  · simp only [Patch.EntryBits,pow_zero]
    exact ⟨fun _ _ _ => bd 0 _,fun _ _ _ => bd 1 _,fun _ _ _ => bd 2 _,fun _ _ _ => bd 3 _⟩
  · intro x
    change _ = (Raw.of (cross K n).lay w).val x
    rw [v,finsum_eq_sum_of_fintype,diag_sum]
    simp only [row,Term.contract,Int.cast_sum,eq,Fin.prod_univ_four]
    iterate 4
      apply Finset.sum_congr rfl
      intro _ _
    apply congrArg (Int.cast (R := K))
    simp only [T]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (loc 0 _ _ ?_) (loc 1 _ _ ?_)) (loc 2 _ _ ?_)) (loc 3 _ _ ?_)
    all_goals
      simp +decide [diag, same, cross, source, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
        Layout.wire]

lemma sum_bound {q : ℕ} {b : ℤ} {f : Label q → ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ 2^q*b := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [Label] using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => b) (fun i _ => h i)

/-- Only two independent labels per round. -/
lemma row_bound {t : Term n} (h : Patch.EntryBits t 0) (x : I n) :
    |row t x| ≤ (2:ℤ)^(2*n) := by
  simp only [Patch.EntryBits,pow_zero] at h
  have z : |row t x| ≤ 2^t.u*(2^t.u*(2^t.v*(2^t.v*1))) := by
    unfold row Term.contract
    iterate 4
      apply sum_bound
      intro _
    rw [abs_mul,abs_mul,abs_mul]
    have step {x y : ℤ} (a : x ≤ 1) (b : 0 ≤ y) (d : y ≤ 1) : x*y ≤ 1 := by
      simpa using mul_le_mul a d b (le_refl (0:ℤ) |>.trans zero_le_one)
    exact (step
      (step (step (h.1 ..) (abs_nonneg _) (h.2.1 ..)) (abs_nonneg _)
        (h.2.2.1 ..)) (abs_nonneg _) (h.2.2.2 ..))
  rw [mul_one,← pow_add,← pow_add,← pow_add] at z
  exact z.trans (pow_le_pow_right₀ (by norm_num) (by have := t.width; omega))

/-- Put the integer multiplier at a single corner. The other tables are unchanged. -/
def scale (t : Term n) (c : ℤ) (p : ℕ) : Term n :=
  {t with t₁ := fun x i j => c * t.t₁ x i j, e := -(p:ℤ)}

lemma scale_bits {t : Term n} (h : Patch.EntryBits t 0) {c : ℤ} {p b : ℕ}
    (hc : |c| ≤ 2^b) : Patch.EntryBits (scale t c p) b := by
  have e : (2:ℤ)^0 ≤ 2^b := pow_le_pow_right₀ (by norm_num) (Nat.zero_le _)
  refine ⟨?_,fun _ _ _ => (h.2.1 ..).trans e,fun _ _ _ => (h.2.2.1 ..).trans e,
    fun _ _ _ => (h.2.2.2 ..).trans e⟩
  intro x i j
  change |c * t.t₁ x i j| ≤ _
  rw [abs_mul]
  simpa only [pow_zero,mul_one] using mul_le_mul hc (h.1 x i j) (abs_nonneg _) (by positivity)

lemma scale_value (t : Term n) (c : ℤ) (p : ℕ) (x : I n) :
    Patch.value (scale t c p) x.1.1 x.2.1 x.1.2 x.2.2 = ((c * row t x : ℤ):ℝ) / (2:ℝ)^p := by
  simp only [Patch.value,scale,row,Term.contract,mul_assoc,← Finset.mul_sum,
    zpow_neg,zpow_natCast,div_eq_inv_mul]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
