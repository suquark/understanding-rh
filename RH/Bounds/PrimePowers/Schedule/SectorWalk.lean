module
public import RH.Bounds.PrimePowers.Gain.Variation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Every actual test of the simplex walk is specified by a vector of
counts. Dropping the same set of coordinates in another order tests the
same point at the same depth. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Run
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def age (b : ι → ℕ) := ∑ i, b i
def depth (t τ M : ℝ) (b : ι → ℕ) := (age b:ℝ) * (t*(τ/M))
def shift (t G M : ℝ) (b : ι → ℕ) (i : ι) := (age b:ℝ)*(t*(G/M)) - t*G*b i
def touch (b : ι → ℕ) (p : ι) (i : ι) := b i + if i = p then 1 else 0

omit [DecidableEq ι] in
lemma age_zero : age (0 : ι → ℕ) = 0 := by simp [age]

lemma next (b : ι → ℕ) (p : ι) : age (touch b p) = age b + 1 := by
  simp [age,touch,Finset.sum_add_distrib]

def up (t G M : ℝ) (b : ι → ℕ) := fun i => shift t G M b i + t*(G/M)

/-- Incrementing p raises every intercept by tG/M and drops just p by tG. -/
theorem shift_touch (t G M : ℝ) (b : ι → ℕ) (p i : ι) :
    shift t G M (touch b p) i = up t G M b i - if i = p then t*G else 0 := by
  simp only [up,shift,next,Nat.cast_add,Nat.cast_one,touch]
  split <;> simp <;> ring

def Base (Ω : Set (ι → ℝ)) (t G M : ℝ) (N : ℕ) (b : ι → ℕ) : Prop :=
  age b < N ∧ shift t G M b ∈ Ω ∧ up t G M b ∈ Ω ∧
    ∀ p, shift t G M (touch b p) ∈ Ω

lemma finite_base (Ω : Set (ι → ℝ)) (t G M : ℝ) (N : ℕ) :
    Finite {b : ι → ℕ // Base Ω t G M N b} := by
  let f : {b : ι → ℕ // Base Ω t G M N b} → (ι → Fin N) :=
    fun b i => ⟨b.val i, lt_of_le_of_lt (Finset.single_le_sum
      (f:=b.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) b.prop.1⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))

/-- At a count vector b the square sum is the penalty for the displacement
of the intercepts. Averaging the children cancels all the linear terms. -/
def energy (t G M : ℝ) (b : ι → ℕ) := ∑ i, (shift t G M b i)^2

lemma energy_sum {M : ℝ} (count : (Fintype.card ι : ℝ) = M) (hm : 0 < M)
    (t G : ℝ) (b : ι → ℕ) :
    ∑ p, energy t G M (touch b p) = M * energy t G M b + t^2 * (G^2 * (M-1)) := by
  have cost : ∑ _ : ι, (G^2 - G^2/M) = G^2*(M - 1) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]
    field_simp
  rw [←cost]
  unfold energy
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let y := up t G M b i
  have per (p : ι) : (shift t G M (touch b p) i)^2 =
      y^2 + if i = p then (y-t*G)^2-y^2 else 0 := by
    rw [shift_touch]
    change (y - if i = p then t*G else 0)^2 = _
    split <;> ring
  simp only [per,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]
  dsimp only [y,up]
  field_simp
  ring

/-- If the current displacement is small, all next tests are admissible.
Otherwise the quadratic term pays the entire a priori bound. -/
lemma covered {R : Set (ι → ℝ)} {t G M r : ℝ} {N : ℕ} {b : ι → ℕ}
    (hr : 0 < r) (sub : ∀ x : ι → ℝ, ‖x‖ ≤ 2*r → x ∈ R)
    (hm : 1 ≤ M) (ht : 0 < t) (hg : 0 < G) (room : t*G ≤ r)
    (early : age b < N) (ok : shift t G M b ∈ R) (near : energy t G M b < r^2) :
    Base R t G M N b := by
  have lo := mul_nonneg ht.le (div_nonneg hg.le (le_trans zero_le_one hm))
  have hi := (mul_le_mul_of_nonneg_left (div_le_self hg.le hm) ht.le).trans room
  have close (i : ι) : |shift t G M b i| < r := by
    have hj : (shift t G M b i)^2 ≤ energy t G M b :=
      Finset.single_le_sum (f := fun j => (shift t G M b j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [abs_of_pos hr] using sq_lt_sq.mp (hj.trans_lt near)
  have h2 : 0 ≤ 2*r := by positivity
  refine ⟨early, ok, sub _ ((pi_norm_le_iff_of_nonneg h2).mpr ?_),
    fun p => sub _ ((pi_norm_le_iff_of_nonneg h2).mpr ?_)⟩
  · intro i
    rw [Real.norm_eq_abs,abs_le,up]
    constructor <;> linarith only [lo,hi,hr,abs_lt.mp (close i)]
  · intro i
    rw [Real.norm_eq_abs,shift_touch,abs_le,up]
    split <;> constructor <;> linarith only [lo,hi,hr,room,mul_pos ht hg,abs_lt.mp (close i)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Run
end
