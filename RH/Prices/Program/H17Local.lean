module
public import RH.Prices.Program.H17Demand

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

open Radial.Peak
variable {v : FinPlace K} {G : Filter (Money K)} {r : Cost K}
    {Z : Kit K} {h : ℝ} {F : Finset (Obj K S)} {Y : Obj K S}

def bias (v : FinPlace K) (h : ℝ) (i : Obj K S) := 4*h - signed v i

/-- Y is the part of the target still wanted. All entries in the
auxiliary word have the same curvature, including the target itself. -/
def band (G : Filter (Money K)) (v : FinPlace K) (F : Finset (Obj K S))
    (Y : Obj K S) (h : ℝ) (r : Cost K) :=
  ∀ a, Credit G v (word F a * Y) (fun p => r p + fee F a h (bias v h))

set_option maxHeartbeats 750000 in
lemma inspect (ops : Finset (Instruction Z S)) (base : G ≤ paper Z) (hp : 0 < h)
    (live : ∀ i ∈ F, i ≠ 0)
    (prev : band G v F Y h (fun p => r p + h)) (a : Obj K S → ℕ) :
    ∀ᶠ p in unpaid G v (word F a * Y) (fun p => r p + fee F a h (bias v h)),
      ∃ j : Obj K S → ℕ, (∀ i ∈ F, slope a h (bias v h) i = quoteAt v h j i) ∧
        Valid Z v F ops p (quoteAt v h j) h := by
  let l : Obj K S → ℝ := bias v h
  let W (b) := word F b * Y

  let m (p) := r p + fee F a h l
  let R := unpaid G v (W a) m
  have ip (b) {i} (hi : i ∈ F) : W (push b i) = i * W b := by
    unfold W
    rw [push_word _ _ hi,mul_comm _ i,mul_assoc]
  have im (b) {i} (hi : i ∈ F) (pos : 0 < b i) : i * W (pop b i) = W b := by
    rw [← ip _ hi,push_pop _ pos]
  have stays : ∀ᶠ p in R, ∀ i ∈ F, signed v i - 2*h < slope a h l i := by
    apply (eventually_all_finset F).mpr
    intro i hi
    have q := prev (push a i)
    rw [show word F (push a i) * Y = _ from ip a hi] at q
    filter_upwards [under m (Credit.leave base (live i hi) q)] with p good
    unfold m at good
    rw [fee_push _ _ _ _ hi] at good
    linarith only [good]
  by_cases active : ∀ i ∈ F, 2 ≤ a i
  case neg =>
    filter_upwards [stays] with _ low
    exfalso
    apply active
    intro i hi
    by_contra! tiny
    have b : (a i:ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ tiny
    have q := low i hi
    unfold Radial.Peak.slope l bias at q
    linarith only [q,mul_le_mul_of_nonneg_left b hp.le]
  let j : Obj K S → ℕ := fun i => a i - 2
  have grid (i) (hi : i ∈ F) : slope a h l i = quoteAt v h j i := by
    unfold quoteAt j
    rw [Nat.cast_sub (active i hi),Nat.cast_ofNat]
    unfold Radial.Peak.slope l bias
    ring
  suffices (∀ᶠ p in R, Valid Z v F ops p (slope a h l) h) by
    filter_upwards [this] with p ok
    refine ⟨j,grid,fun i hi => ?_,fun u hu t ht hc => ?_,fun u hu eq hi hj hk => ?_⟩
    · rw [← grid _ hi]
      exact ok.1 i hi
    · rw [← grid _ hc,← grid _ hu,← grid _ ht]
      exact ok.2.1 u hu t ht hc
    · rw [← grid _ hi,← grid _ hj,← grid _ hk]
      exact ok.2.2 u hu eq hi hj hk
  have pos (i) (hi : i ∈ F) : 0 < a i := Nat.lt_of_lt_of_le (by decide) (active i hi)
  have back {i} (hi : i ∈ F) (j) : slope a h l j - 2*h ≤ slope (pop a i) h l j ∧
      slope (pop a i) h l j ≤ slope a h l j := by
    have b := slope_push (pop a i) h l hp i j
    rw [push_pop _ (pos i hi)] at b
    constructor <;> linarith only [b.1,b.2]
  have fixed (b) (e : W b = W a) : ∀ᶠ p in R, fee F a h l < h + fee F b h l := by
    have q := prev b
    rw [show word F b * Y = W a from e] at q
    filter_upwards [under m q] with p good
    unfold m at good
    linarith only [good]
  have high : ∀ᶠ p in R, ∀ i ∈ F, slope a h l i ≤ height i p + signed v i + 2*h := by
    apply (eventually_all_finset F).mpr
    intro i hi
    have q := Credit.enter base (live i hi) (prev (pop a i))
    rw [show i * (word F (pop a i) * Y) = _ from im a hi (pos i hi)] at q
    filter_upwards [under m q] with p good
    unfold m at good
    rw [fee_pop _ _ _ _ hi (pos i hi)] at good
    linarith only [good]
  have pair : ∀ᶠ p in R, ∀ i ∈ F, ∀ j ∈ F, i*j ∈ F →
      |slope a h l (i*j) - (slope a h l i + slope a h l j)| ≤ 6*h := by
    apply (eventually_all_finset F).mpr
    intro i hi
    apply (eventually_all_finset F).mpr
    intro j hj
    by_cases hk : i*j ∈ F
    case neg => exact Eventually.of_forall fun _ h => (hk h).elim
    have enough : 0 < pop a i j := by
      by_cases q : j=i
      · subst j; simp [pop]; exact lt_of_lt_of_le (by decide) (active i hi)
      simpa [pop,q] using pos j hj
    have front := fixed (push (push (pop a (i*j)) i) j) (by
      rw [ip _ hj,ip _ hi,←mul_assoc,mul_comm j i,im _ hk (pos _ hk)])
    have rear := fixed (push (pop (pop a i) j) (i*j)) (by
      rw [ip _ hk,mul_assoc,im _ hj enough,im _ hi (pos _ hi)])
    filter_upwards [front,rear] with p lo u
    intro _
    rw [fee_push _ _ _ _ hj,fee_push _ _ _ _ hi,fee_pop _ _ _ _ hk (pos _ hk)] at lo
    rw [fee_push _ _ _ _ hk,fee_pop _ _ _ _ hj enough,fee_pop _ _ _ _ hi (pos _ hi)] at u
    have rise := slope_push (pop (pop a i) j) h l hp j (i*j)
    rw [push_pop _ enough] at rise
    exact abs_le.mpr ⟨by linarith only [u,(back hi j).1,(back hi (i*j)).2,rise.1],
      by linarith only [lo,(back hk i).2,(back hk j).2,(slope_push (pop a (i*j)) h l hp i j).2]⟩
  apply (show (∀ᶠ p in R, ∀ u ∈ ops, u.holds v F p (slope a h l) h) → _ from
    fun last => high.and (pair.and last))
  apply (eventually_all_finset ops).mpr
  rintro ⟨w,i,j,k,b,valid⟩ _
  simp only [Instruction.holds,eventually_imp_distrib_left]
  intro same hi hj hk
  subst w
  have child (e) (he : e ∈ F) : Credit G v (e * W (pop a i))
      (fun p => r p + h + fee F (push (pop a i) e) h l) := by
    rw [← ip _ he]
    exact prev _
  have q := valid base _ (child j hj) (child k hk)
  rw [im a hi (pos i hi)] at q
  filter_upwards [under m q] with p good
  rw [ite_apply] at good
  unfold m at good
  rw [fee_push _ _ _ _ hj,fee_push _ _ _ _ hk,fee_pop _ _ _ _ hi (pos i hi)] at good
  rcases lt_max_iff.mp (sub_lt_iff_lt_add.mpr good) with g|g
  · linarith only [g,(back hi j).2,le_max_left (slope a h l j) (slope a h l k)]
  · linarith only [g,(back hi k).2,le_max_right (slope a h l j) (slope a h l k)]


end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
