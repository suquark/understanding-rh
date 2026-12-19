module
public import RH.Bounds.Demand.DemandGroup

/-! k² copies require k log C extra units of diagonal entropy.
    k enters the tolerance test, not the ordinary coefficient. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K]

/-- The same family of rows supports all the finitely many multiplications
and restrictions made at a given accuracy. -/
structure Products (G : Filter (Obj K Plane → ℝ)) : Prop where
  res : ∀ {x y : Obj K Plane}, x.Res y → ∀ᶠ p in G, p y ≤ p x
  mul : ∀ {x y : Obj K Plane}, x ≠ 0 → y ≠ 0 → ∀ᶠ p in G, p (x*y) = p x+p y

variable {G : Filter (Obj K Plane → ℝ)} (rows : Products G)
include rows
lemma Products.one : ∀ᶠ p in G, p (1 : Obj K Plane) = 0 := by
  filter_upwards [rows.mul (x:=1) (y:=1) one_ne_zero one_ne_zero] with p e
  rw [one_mul] at e
  linarith

lemma Products.power {x : Obj K Plane} (h : x ≠ 0) (d : ℕ) :
    ∀ᶠ p in G, p (x^d) = (d:ℝ) * p x := by
  induction d with
  | zero => simpa using rows.one
  | succ d ih =>
    filter_upwards [ih, rows.mul (pow_ne_zero d h) h] with p a b
    rw [pow_succ,b,a,Nat.cast_succ,add_mul,one_mul]


open SquareCopy OAI.NumberTheory.ExtendedRiemannHypothesis.GridReveal
variable {P Q A X : Type} [Fintype P] [Nonempty P] [Fintype Q]
    [Finite X] [Finite A] [Nonempty A] [DecidableEq A]

omit [Finite X] [DecidableEq A] [Nonempty P] in
theorem compensate {R I : Type} [Fintype R] [Finite I] [Nonempty I]
    (a : P → Plane) (d : R → Plane) (U V : Obj K Plane) (hu : U ≠ 0) (hv : V ≠ 0)
    {k C : ℕ} (hk : 0 < k) (hc : 0 < C)
    (count : Nat.card I ≤ Nat.card A ^ (k*k) * C ^ k)
    {out inp : ℝ} (nn : 0 ≤ inp)
    (high : ∀ {η : ℝ}, 0 < η → ∀ᶠ p in G, p (Raw.label K d I).obj * log 2 ≤
      inp * log (Nat.card I) + η)
    (low : ∀ {η : ℝ}, 0 < η → ∀ᶠ p in G, -η ≤
      p (Raw.label K a A).obj * log 2 - out * log (Nat.card A))
    (src : (U^(k*k) * (Raw.label K d I).obj).Res
      (V^(k*k) * (Raw.label K a A).obj^(k*k))) :
    ∀ᶠ p in G, (k:ℝ)^2 * (p V * log 2 - p U * log 2 -
      (inp - out) * log (Nat.card A))
          ≤ (k:ℝ) * (1 + inp * log C) := by
  let G := (Raw.label K a A).obj
  have hg : G ≠ 0 := Raw.label_ne K a A
  have cap : log (Nat.card I) ≤ (k:ℝ)^2 * log (Nat.card A) + k*log C := by
    have bound := log_le_log (by exact_mod_cast (Nat.card_pos (α:=I))) (show (Nat.card I:ℝ) ≤
        (↑(Nat.card A ^ (k*k) * C^k):ℝ) by exact_mod_cast count)
    have pos : 0 < Nat.card A := Nat.card_pos
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_pow,
      log_pow,log_pow,Nat.cast_mul,← sq] at bound
    exact bound
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  filter_upwards [rows.res src,
    rows.mul (pow_ne_zero (k*k) hu) (Raw.label_ne K d I),
    rows.mul (pow_ne_zero (k*k) hv) (pow_ne_zero (k*k) hg),
    rows.power hu (k*k),rows.power hv (k*k),rows.power hg (k*k),
    high (half_pos kp),low (div_pos (half_pos kp) (sq_pos_of_pos kp))]
    with p le u v m n g c e
  change p (V^(k*k) * G^(k*k)) ≤ _ at le
  rw [u,v,m,n,g,Nat.cast_mul,← sq] at le
  have bottom : (k:ℝ)^2 * (out * log (Nat.card A) -
      p G * log 2) ≤ k/2 := by
    apply (le_div_iff₀' (sq_pos_of_pos kp)).mp
    rw [← neg_le_neg_iff,neg_sub]
    exact e
  have top := mul_le_mul_of_nonneg_left cap nn
  linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ log 2 by positivity),
    top,bottom,c]

/-- Input and output copy prices can be proved by different methods.
Only an upper bound for the larger diagonal and a lower bound for the old
diagonal enter the estimate. -/
theorem increment
    (L : Layout Plane X) (T : X → K) (x : X → A) (a : P → Plane) (b : Q → Plane)
    (nz : T ≠ 0)
    (hx : ∀ i : P, ∀ j l, T j ≠ 0 → T l ≠ 0 → L.rel (a i) j l → x j = x l)
    {out inp : ℝ} (nn : 0 ≤ inp)
    (high : ∀ (I : Type) [Finite I] [Nonempty I] {η : ℝ}, 0 < η → ∀ᶠ p in G,
      p (Raw.label K (Sum.elim a b) I).obj * log 2 ≤ inp * log (Nat.card I) + η)
    (low : ∀ {η : ℝ}, 0 < η → ∀ᶠ p in G,
      -η ≤ p (Raw.label K a A).obj * log 2 - out * log (Nat.card A))
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ p in G, p (attached L T x b).obj * log 2 ≤ p (Raw.of L T).obj * log 2 +
      (inp - out) *
      log (Nat.card A) + δ := by
  let C := overhead (Fintype.card P + Fintype.card Q + 1) (Nat.card A)
  let D := 1 + inp * log C
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (D/δ))
  have kp := (le_max_left ..).trans_lt hk
  have good := (div_lt_iff₀ pos).mp ((le_max_right ..).trans_lt hk)
  have ha : 0 < Nat.card A := Nat.card_pos
  have hc : 0 < C := overhead_pos (Nat.succ_pos _) ha
  have kn : 0 < k := by exact_mod_cast kp
  obtain ⟨I,fi,ne,count,src⟩ := packet L T x a b hx k kn
  filter_upwards [compensate rows a (Sum.elim a b) _ _ (Raw.obj_ne.mpr nz)
      (live L T x b nz) kn hc count nn (fun h => high I h) (fun h => low h) src] with p e
  rw [sq,mul_assoc] at e
  have h := (le_of_mul_le_mul_left e kp).trans good.le
  linarith only [le_of_mul_le_mul_left h kp]

end Certified.Watch.Direct
end
