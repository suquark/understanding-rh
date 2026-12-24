module
public import Supplement.Matrix.MatrixDemand
public import RH.Certificates.Detection.RationalProgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer/rational schedule for the power and the two-site label maps.
The alphabet is Fin n and the denominator in the requested accuracy is
part of the rational input. No logarithm or real equality is evaluated. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open ExactPrice.RationalOnly
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Schedule
variable {n : ℕ}

def adic (p u : ℕ) := Nat.findGreatest (fun k => p^k ∣ u) u

def upper (x y : Grid) : ℚ := (Request.span ![x,y] 0).2
def budget (x y : Grid) (ε : ℚ) := ⌈8*(2*upper x y+1)/ε⌉₊
def cap (p : ℕ) (s : Fin n → ℕ) := Finset.univ.sup fun i => adic p (s i)
def length (x y : Grid) (ε : ℚ) (p : ℕ) (s : Fin n → ℕ) :=
  powerCap (cap p s) (budget x y ε)

def score (p : ℕ) (s : Fin n → ℕ) {N : ℕ} (w : Fin N → Fin n) :=
  ∑ i, adic p (s (w i))

def labels (p : ℕ) (s : Fin n → ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin N → Fin n)).image (score p s)

def members (p : ℕ) (s : Fin n → ℕ) (N t : ℕ) : Finset (Fin N → Fin n) :=
  Finset.univ.filter fun w => score p s w = t

theorem adic_eq {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) : adic p u = padicValNat p u := by
  let : Fact p.Prime := ⟨hp⟩
  refine Nat.findGreatest_eq_iff.mpr ⟨(padicValNat_le_nat_log u).trans (Nat.log_le_self p u),
    fun _ => pow_padicValNat_dvd,fun k h _ => ?_⟩
  exact fun a => h.not_ge ((padicValNat_dvd_iff_le hu).mp a)

theorem score_eq {p : ℕ} (hp : p.Prime) (s : Fin n → ℕ) (hs : ∀ i, s i ≠ 0)
    (N : ℕ) : (score p s : (Fin N → Fin n) → ℕ) =
      total (fun i => padicValNat p (s i)) N := by
  funext w
  simp [score,total,adic_eq hp (hs _)]

theorem labels_eq {p : ℕ} (hp : p.Prime) (s : Fin n → ℕ) (hs : ∀ i, s i ≠ 0)
    (N : ℕ) : labels p s N = groups (total (fun i => padicValNat p (s i)) N) := by
  rw [labels, score_eq hp s hs]
  rfl

theorem members_eq {p : ℕ} (hp : p.Prime) (s : Fin n → ℕ) (hs : ∀ i, s i ≠ 0)
    (N t : ℕ) : (members p s N t).card =
      Nat.card (Fibre (total (fun i => padicValNat p (s i)) N) t) := by
  rw [members,score_eq hp s hs,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem width (x y : Grid) : dist (Survey.site x) (Survey.site y) ≤ (upper x y:ℝ) :=
  (Request.span_spec ![x,y] 0).2.1

variable {K : Subfield ℂ} [NumberField K] [PrimeBase K]
    (Z : Kit K) (d : Unified.Task K) (p : ↥d.primes)

theorem enough (x y : Grid) {ε : ℚ} (he : 0 < ε) :
    2 * fee (atTask Z d p) (Survey.site x) (Survey.site y) ≤
      budget x y ε * ((ε:ℝ)/2/2) := by
  have le : (8 * (2 * (upper x y:ℝ) + 1)) / (ε:ℝ) ≤ budget x y ε := by
    exact_mod_cast Nat.le_ceil (8*(2*upper x y+1)/ε)
  have hp : (0:ℝ) < ε := by exact_mod_cast he
  let D := dist (Survey.site x) (Survey.site y)
  have hfee : fee (atTask Z d p) (Survey.site x) (Survey.site y) = (D + D) * log 2 + 1 := by
    change (Flat.width {Survey.site x,Survey.site y} + D) * log 2 + 1 = _
    rw [Flat.Cap.width_pair]
  have logle : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have cap : D ≤ (upper x y:ℝ) := width x y
  have nn : 0 ≤ D := dist_nonneg
  rw [hfee]
  linarith only [mul_le_mul_of_nonneg_left logle nn,cap,(div_le_iff₀ hp).mp le]

theorem price_of_length [NeZero n] (x y : Grid) (s : Fin n → ℕ) (h : ∀ i, s i ≠ 0)
    (hd : 0 < dist (Survey.site x) (Survey.site y)) {ε : ℚ} (he : 0 < ε) {N : ℕ}
    (hn : length x y ε p.val.resPrime.val s ≤ N) :
    ∀ᶠ u in demand Z, |localPrice d p x y (fun i => (s i:K)) u -
      phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < ε := by
  have nz (i : Fin n) : (s i : K) ≠ 0 := Nat.cast_ne_zero.mpr (h i)
  have hp : (0:ℝ) < ε := by exact_mod_cast he
  have hcap (i) : padicValNat p.val.resPrime.val (s i) ≤ cap p.val.resPrime.val s := by
    rw [←adic_eq p.val.resPrime.property (h i)]
    exact Finset.le_sup (f:=fun j => adic p.val.resPrime.val (s j)) (Finset.mem_univ i)
  apply strict (Z:=Z) (.mul d.rate (.var (Algebraic.P d p (entry x y fun i => (s i:K))))) hp
  exact unsnap Z d p x y _ (live nz) (fun z =>
      |z-phi p.val.resPrime.val s d.rate (dist (Survey.site x) (Survey.site y))| < (ε:ℝ)/2)
    (approx_of_length (atTask Z d p) _ _ _ (fun i => padicValNat p.val.resPrime.val (s i))
      nz (fun i => int_rate d p (s i) (h i)) rfl hd (half_pos hp)
      hcap (enough Z d p x y he) hn)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords.Schedule
end
