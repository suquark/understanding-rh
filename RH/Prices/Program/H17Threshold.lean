module
public import RH.Prices.Program.H17Descent
public import RH.Prices.Program.H17Depth
public import RH.Prices.Program.H17Cut

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Ledger.Docket.HeightRows
variable {Z : Kit K} {h : ℝ} (x : Leaf K) {L : Obj K x.S → ℕ} (F : Finset (Obj K x.S))

lemma root_height (p : Money K) :
    height (x.current) p = p (Raw.of x.L x.T).obj * log 2 := by
  rw [height,Desk.current,← Raw.map_obj]
  change p (Raw.of ((x.L.map (returnTo x.y)).map Subtype.val) x.T).obj * _ = _
  rw [x.fixed x.cover]

/-- Costs are counted in bits on every row. The residue prime enters only
when the target deficit is converted to one local order. -/
def due (k : ℕ) (h : ℝ) :=
  (k:ℝ) * log 2 / (x.power:ℝ) + 3*h

def openRow (Z : Kit K) (ops : Finset (Instruction Z x.S)) (v : x.s) (k : ℕ) (h : ℝ) (p : Money K) :=
  ∃ j, Valid Z v.val F ops p (quoteAt v.val h j) h ∧
    height (x.current) p - due x k h ≤ quoteAt v.val h j x.current

/-- Select the least target deficit among the valid rows, capped above.
A single request at the prime then covers every failing binary comparison. -/
theorem alternatives (Z : Kit K) (ops : Finset (Instruction Z x.S))
    (live : ∀ i ∈ F, i ≠ 0) (target : x.current ∈ F)
    (v : x.s) (hp : 0 < h)
    (small : ∀ᶠ p in paper Z, ∀ i ∈ F, height i p ≤ L i)
    (many : allowance F h L ≤ (x.power:ℝ)*h) (scale : 1/(Plan.budget x:ℝ) ≤ h) :
    ∃ C : Finset (Plan.Candidate x), ∀ᶠ p in paper Z,
      ∃ U : ↥(Plan.admissible x v C), Plan.cheapAt x p U.val ∧
        ∀ j < x.limit, ¬openRow x F Z ops v j h p → Plan.near x v (j+1) U.val := by
  let gaps (p : Money K) : Set ℝ := insert (due x x.limit h)
    {t | ∃ j, Valid Z v.val F ops p (quoteAt v.val h j) h ∧
      t = height x.current p - quoteAt v.val h j x.current}
  have finite (p : Money K) : (gaps p).Finite := by
    let cap := ⌊(height x.current p + 2*h)/(2*h)⌋₊
    apply Set.Finite.insert
    apply ((Set.finite_Iic cap).image (fun j : ℕ =>
      height x.current p - (signed v.val x.current + 2*h*(j:ℝ)))).subset
    rintro _ ⟨j,ok,rfl⟩
    refine ⟨j x.current, Nat.le_floor ?_, rfl⟩
    rw [le_div_iff₀ (by positivity : 0 < 2*h),mul_comm]
    have hi := ok.1 x.current target
    unfold quoteAt at hi
    linarith only [hi]
  have top (p : Money K) : due x x.limit h ∈ (finite p).toFinset :=
    (finite p).mem_toFinset.mpr (Set.mem_insert _ _)
  let T (p : Money K) := (finite p).toFinset.min' ⟨_,top p⟩
  have ceiling (p : Money K) :
      signed v.val x.current + T p ≤ signed v.val x.current + due x x.limit h :=
    add_le_add_right (Finset.min'_le _ _ (top p)) _
  have all : ∀ᶠ p in paper Z, ∀ j, Valid Z v.val F ops p (quoteAt v.val h j) h →
      quoteAt v.val h j x.current ≤ height x.current p - T p := by
    refine Eventually.of_forall fun p j ok => ?_
    have u : T p ≤ height x.current p - quoteAt v.val h j x.current :=
      Finset.min'_le _ _ ((finite p).mem_toFinset.mpr (Or.inr ⟨j,ok,rfl⟩))
    linarith only [u]
  have pay := upper_price ops le_rfl hp live small target T _ ceiling all x.power
  obtain ⟨C,ok⟩ := LeafCut.offer v.val _ (G:=paper Z) le_rfl (pay _ _ _ (Plan.powered x x.power))
  refine ⟨insert 0 C,?_⟩
  filter_upwards [ok] with p pricesAt
  have low (j : ℕ) (lt : j < x.limit) (fail : ¬openRow x F Z ops v j h p) :
      due x j h ≤ T p := by
    have member : T p ∈ gaps p := (finite p).mem_toFinset.mp (Finset.min'_mem _ _)
    rcases member with upper|⟨w,valid,price⟩
    · rw [upper]
      have := HeightCount.log_pos
      unfold due
      gcongr
    · by_contra! bad
      exact fail ⟨w,valid,by linarith only [price,bad]⟩
  have pos : 0 < (x.power:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have lp := Real.log_pos v.val.one_lt_step
  let r := (x.power:ℝ)*(T p - 3*h)/log v.val.step
  by_cases enough : 3*h ≤ T p
  case neg =>
    refine ⟨⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., Plan.near_zero x v⟩⟩,
      fun n => (n rfl).elim,fun j lt fail => (enough (le_trans ?_ (low j lt fail))).elim⟩
    exact le_add_of_nonneg_left (div_nonneg (mul_nonneg (Nat.cast_nonneg _) HeightCount.log_pos.le) pos.le)
  obtain ⟨U,inside,hi,b⟩ := pricesAt (-⌊r⌋)
  have close (j : ℕ) (unpaid : due x j h ≤ T p) :
      Plan.near x v (j+1) U := by
    intro y
    apply ((v.val.abv_le_step_zpow_iff _ _).mpr (hi y)).trans_lt
    apply (Real.log_lt_log_iff (zpow_pos v.val.step_pos _) (by positivity)).mp
    rw [Real.log_zpow,Real.log_zpow]
    push_cast
    have deficit := mul_le_mul_of_nonneg_left unpaid pos.le
    unfold due at deficit
    have order := mul_lt_mul_of_pos_right (Int.lt_floor_add_one r) lp
    rw [show r * log v.val.step = _ from div_mul_cancel₀ _ lp.ne'] at order
    linarith only [order,deficit,mul_div_cancel₀ ((j:ℝ)*log 2) pos.ne']
  have start : Plan.near x v 0 U := fun y =>
    (close 0 (by simpa [due] using enough) y).trans_le (zpow_le_zpow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega))
  refine ⟨⟨U,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem inside,start⟩⟩,
    fun nz => ?_,fun j lt fail => close j (low j lt fail)⟩
  have t := b nz
  rw [Int.cast_neg] at t
  have cost := (le_div_iff₀ lp).mp (show (⌊r⌋:ℝ) ≤ (x.power:ℝ)*(T p - 3*h)/log v.val.step
    from Int.floor_le r)
  linarith only [t,many,cost,mul_le_mul_of_nonneg_left scale pos.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
