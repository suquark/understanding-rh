import RH.Digits.Assembly.WholeTable
import RH.Digits.Increments.WholeEndpoint
import RH.Digits.Assembly.WholeWidths
import RH.Digits.Assembly.WholeWidthsPair
import RH.Digits.Comparison.WholePaid

/-! Charge the same split in the ordinary table and in the residue table
with the vertical copy. For the residue table without this copy, reduce
the completed ordinary table and send only the mask vector to the right. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified PriceDescent.Window
open Filter Certified Certified.Watch NumberField Thermal.Witness
open scoped Classical

namespace UniformDigits
open Whole

theorem BinaryInitial.Paid.pair {Ω : Type*} {G : Filter Ω} {k I X : Type}
    [Field k] [Finite I] [Nonempty I] [Finite X] [AddCommGroup X]
    {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)}
    {V W : View Plane I} {n : ℕ} {b : I → Fin n → ZMod 2} {z f e δ : ℝ}
    (h : BinaryInitial.Paid p J V W b z f e) (rows : Direct.Table (G.map p))
    (A B : Plane) (x : I → X)
    (fee : (‖A‖ + ‖B‖ - (Cell.hull {A,B}).width) * Real.log (Nat.card X) ≤ δ) :
    BinaryInitial.Paid p J (twoCopies V A B x) (twoCopies W A B x)
      (b ∘ Prod.fst) z f (e+δ) := by
  rw [sub_mul] at fee
  refine h.advance _ _ _ fee
    (fun _ he => eventually_map.mp (twoCopies_upper rows V A B x he))
    ?_
  unfold twoCopies
  rw [sup_right_comm]
  exact twoCopies_lower J (W ⊔ View.copy Reflection.Mirror.tip b) A B x

namespace Whole.Paid
open BinaryCompute (Params Index atPosition)
open BinaryFanPaid (budget)
open UniformPrice (c)
open OnePeriod (block)

set_option exponentiation.threshold 6000 in
/-- The height dominates N times the 5000-th power of every position
precision. This bound is independent of the lane count. -/
private theorem dominates (v : Params) (i : Index v) (a : ℕ) (ha : 5001 ≤ a) :
    v.N * (atPosition v i).B^5000 ≤ (BinaryCompute.firstRadius v)^a := by
  have hN : 0 < v.N := by have := v.budget; omega
  let b := v.N - v.m + v.P + 1
  have hb : 2 ≤ b := by have := v.budget; dsimp [b]; omega
  have h : v.N ≤ BinaryCompute.firstRadius v := calc
    v.N ≤ 2*b := by have := v.budget; dsimp [b]; omega
    _ ≤ b*b := Nat.mul_le_mul_right _ hb
    _ = b^2 := (sq b).symm
    _ ≤ b^40 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB : (atPosition v i).B ≤ BinaryCompute.firstRadius v :=
    BinaryCompute.current_le (atPosition v i)
  refine (Nat.mul_le_mul h (Nat.pow_le_pow_left hB 5000)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (hN.trans_le h) ha

/-- The difference between the sum of the two radii and the half
perimeter equals sqrt(H²+1)−H. Multiplying by 2H gives at most one. -/
private theorem small_gap (H : ℕ) :
    (‖xMinus H‖ + ‖xPlus H‖ - (Cell.hull {xMinus H,xPlus H}).width) *
      (2 * (H:ℝ)) ≤ 1 := by
  have sq : (radius H)^2 = (H:ℝ)^2 + 1 := Real.sq_sqrt (by positivity)
  rw [minus_norm, plus_norm, split_width]
  nlinarith only [sq, sq_nonneg (radius H - H)]

theorem pair_charge (v : Params) (i : Index v) (n : ℕ) :
    (‖xMinus (splitHeight v)‖ + ‖xPlus (splitHeight v)‖ -
      (Cell.hull {xMinus (splitHeight v), xPlus (splitHeight v)}).width) *
      Real.log (Nat.card (Labels v n)) ≤ n / ((atPosition v i).B : ℝ)^5000 := by
  let H := splitHeight v
  let B : ℝ := (atPosition v i).B
  have hB : 0 < B := Nat.cast_pos.mpr (BinaryCompute.B_pos _)
  let d := ‖xMinus H‖ + ‖xPlus H‖ - (Cell.hull {xMinus H,xPlus H}).width
  have hd : 0 ≤ d := by
    unfold d
    rw [minus_norm, plus_norm, split_width]
    linarith only [show (H:ℝ) ≤ radius H from
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one)]
  have h : (v.N:ℝ) * B^5000 ≤ (H:ℝ) := by
    have t := Nat.cast_le (α:=ℝ) |>.mpr (dominates v i 6000 (by decide))
    rw [Nat.cast_mul, Nat.cast_pow] at t
    exact t
  have e : d * ((v.N:ℝ) * B^5000) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (h.trans ?_) hd).trans (small_gap H)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two
  change d * Real.log (Nat.card (Fin n → ZMod (2^v.N))) ≤ (n:ℝ) / B^5000
  rw [log_labels]
  apply (le_div_iff₀ (pow_pos hB 5000)).mpr
  calc
    _ = (n:ℝ) * c * (d * ((v.N:ℝ) * B^5000)) := by ring
    _ ≤ n * c := mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg _) (by linarith only [UniformPrice.c_bounds.1])) e
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) UniformPrice.c_bounds.2.le

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
    {Z : Kit K} {j₀ : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2}

set_option maxRecDepth 4000

def liftCost (P : Paired Z j₀ ρ G) (v : Params) (n : ℕ) (i : Index v) (a : Ω) : ℝ :=
  (P.old a).H (Observation.centerRaw K (atBase v n i)).obj +
    budget (atPosition v i) n

theorem lift_paid (P : Paired Z j₀ ρ G) (v : Params) (i : Index v) :
    let d := atPosition v i
    let n := block v
    BinaryInitial.Paid (fun a => (P.old a).h) P.sheet
      (atBase v n i) (atFull v n i) (fun a => a.1.1.b) (budget d n)
      (BinaryFanPaid.floor d n) (5*n/(d.B:ℝ)^200) := by
  let n := block v
  let _ : Nonempty (Weight.Table.Raw (atPosition v i) n) :=
    ⟨Weight.Table.rawZero _ _⟩
  have rows := BinaryBalance.direct P
  have paid := OnePeriod.raw v i (fun a => (P.old a).h) P.sheet rows
  exact (paid.pair rows _ _ (zLabel v n i) (pair_charge v i n)).mono_err
    (raw_budget (atPosition v i) n)

/-- The centered label at the origin separates the assignments after reduction. -/
theorem reduce_center (P : Paired Z j₀ ρ G) {I : Type} [Finite I] [Nonempty I]
    (V : View Plane I) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in G, P.sheet.center V a ≤ (P.old a).H (Observation.centerRaw K V).obj + ε := by
  let T := V.center.expand (1 : I → 𝓞 ℚ)
  have map {k : Type} [Field k] (φ : 𝓞 ℚ →+* k) :
      V.center.expand (1 : I → k) = φ ∘ T := by
    rw [← V.center.expand_hom φ]
    simp [Function.comp_def]; rfl
  have nz : ρ ∘ T ≠ 0 := (map ρ) ▸ Ice.center_live V
  filter_upwards [P.under V.center.layout T nz he] with a ha
  change P.sheet.center V a ≤
    (P.old a).H (Setting.ticket V.center.layout (V.center.expand (1 : I → K))) + ε
  rw [P.sheet.center_eq, map ρ, map j₀, P.sheet.toFamily.on_live _ _ nz]
  exact ha

theorem lift_upper (P : Paired Z j₀ ρ G) (v : Params) (i : Index v) :
    let n := block v
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in G,
      P.sheet.center (atFull v n i) a ≤ liftCost P v n i a + ε := by
  intro n ε he
  let d := atPosition v i
  let g : Block v n i → BinaryCompute.Masks d n := fun e => e.1.1.2.1
  have full : atFull v n i = atBase v n i ⊔ View.copy (BinaryView.rightSite d) g := by
    apply View.ext
    intro s a b
    exact ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩
  have price : ‖BinaryView.rightSite d‖ * Real.log (Nat.card (BinaryCompute.Masks d n)) =
      budget d n := by
    rw [BinaryView.rightSite,norm_smul,Real.norm_of_nonneg (by positivity),norm_axis,
      BinaryCompute.Masks,log_labels,budget,c]
    ring
  filter_upwards [reduce_center P (atBase v n i) he,
    copy_price P.sheet (atBase v n i) (BinaryView.rightSite d) g] with a upper copy
  rw [full, liftCost]
  rw [price] at copy
  unfold d at copy
  linarith only [upper,copy]

theorem lift_mirror (P : Paired Z j₀ ρ G) (v : Params) (i : Index v) :
    let d := atPosition v i
    let n := block v
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in G, liftCost P v n i a + n*(c - 3*c/(d.B:ℝ)^120) ≤
      P.sheet.center (atFull v n i ⊔ View.copy !₂[0,1] (fun a => a.1.1.b)) a + ε :=
  (lift_paid P v i).mirror (atPosition v i).precision_min le_rfl

end Whole.Paid
end UniformDigits
end
