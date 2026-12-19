module
public import RH.Coefficients.Payments.SectorWeightRules
public import RH.Coefficients.Payments.SectorPhase

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

variable {K : Type} [Field K] {p : ℕ} {D : LocalData R K p} {t : ℝ}

namespace Comparison
variable {J : Comparison G D t L}
    {X Y : Type} {T : Bose R L X} {U : J.Space Y} {e : X → Y}
    {w v : BoseWeight K L X} {a b : ℝ}

open LocalData Score
variable {q : Bool}
variable [CharZero K] {A B : ℝ → ℝ} {x y z η : Signal R L X} {f g : PL} {n : ℕ}
def Rated (J : Comparison G D t L) (q : Bool) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) (A : ℝ → ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : J.Space Y⦄ ⦃e : X → Y⦄, (J.basic T).Into U e →
    ∀ ⦃η δ⦄, J.Demand U q n f η δ →
      J.Paid U (D.atom q (Signal.rename e x * η)) (A δ)

omit [CharZero K] in
lemma old_taps (he : (J.basic T).Into U e) (r : ℝ) :
    T.Embeds (U.atScale r) e := by
  simpa only [basic,Weighted.zero_eval] using he.go r

omit [CharZero K] in
lemma old_paid [Finite X] (he : (J.basic T).Into U e) (x : Signal R L X) :
    payable D J.P t U.ρ 0 (Signal.rename e x) :=
  he.pay J.scalar.ultra (payable.zero_rows J.scalar x)

omit [CharZero K] in
lemma old_product [Finite X] (he : (J.basic T).Into U e) (x : Signal R L X)
    {η : Signal R L Y} {c : ℝ} (hw : payable D J.P t U.ρ c η) :
    payable D J.P t U.ρ c (Signal.rename e x * η) := by
  simpa only [zero_add] using (old_paid he x).mul J.scalar.ultra hw

namespace Rated

/-- A test remains valid after every further extension. -/
lemma extended [Finite Y] (hx : J.Rated q T n x f A) (he : (J.basic T).Into U e)
    {η : Signal R L Y} {δ : ℝ} (hη : J.Demand U q n f η δ) :
    J.Prepaid U (D.atom q (Signal.rename e x * η)) (A δ) := by
  intro _ _ _ _ he'
  rw [D.rename_atom q (hη.vanish.mul_left _), map_mul, Signal.rename_rename]
  exact hx (he.trans he') (hη.rename he')

/-! ## Linear operations -/

lemma mono (hx : J.Rated q T n x f A) (hle : g ≤ f) : J.Rated q T n x g A := by
  intro _ _ _ _ he _ _ hη
  exact hx he (hη.mono hle)

lemma smul (hx : J.Rated q T n x f A) (r : R) : J.Rated q T n (r • x) f A := by
  intro _ _ _ _ he _ _ hη
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r)

lemma add (hx : J.Rated q T n x f A) (hy : J.Rated q T n y g B) :
    J.Rated q T n (x + y) (f ⊓ g) (fun d => A d + B d) := by
  intro _ _ _ _ he _ δ hη
  rw [map_add, add_mul, D.atom_add q (hη.vanish.mul_left _) (hη.vanish.mul_left _)]
  exact (hx he (hη.mono inf_le_left)).mul (hy.extended he (hη.mono inf_le_right))

/-- One-sided product: test x against y times the given test signal. -/
lemma mul [Finite X] {c : ℝ} (hx : J.Rated q T n x (.const c) A) (hy : T.Taps y 0) :
    J.Rated q T n (x * y) (.const c) A := by
  intro _ _ _ _ he _ δ hη
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (d:=n*D.beta+δ-c) (hη.vanish.mul_left _)
    (old_product he y hη.ok) (fun r => ?_) hη.pos (by linarith))
  simpa using Bose.Taps.mul (a := 0) ((old_taps he r).taps hy) (hη.of_const r)

/-! ## Arithmetic rules -/

variable [Fact p.Prime] [Finite X]

lemma bottom : J.Rated false T 0 x f 0 := by
  intro _ _ _ _ he _ _ hη
  exact (J.atom_paid (hη.vanish.mul_left _) (old_product he x hη.ok) le_rfl).free

lemma divisible (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : J.Rated q T n x f 0 := by
  obtain ⟨y,rfl⟩ := hx
  intro _ _ _ e he η _ hη
  rw [map_mul,map_natCast,mul_assoc]
  exact (J.phase_by_budget hn (hη.vanish.mul_left _) (old_product he y hη.ok)).free

/-- The correction uses exp(X/p). Its argument carries one extra p-charge. -/
lemma by_residue (hz : J.Rated true T p z g 0) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : J.Rated false T 1 x f 0 := by
  intro Y _ U e he η δ hη
  have h0 := hη.vanish.mul_left (Signal.rename e x)
  have hf := hη.frob hfg
  have hneg : J.Demand U true p g (-(η^p)) (p*δ) := by
    simpa only [neg_one_smul] using hf.smul (-1:R)
  have he₀ := J.integral_phase_frob h0 (old_product he x hη.ok)
  have hq : J.Integral U (D.atom true (Signal.rename e (x ^ p - z) * -(η ^ p))) := by
    obtain ⟨y,hy⟩ := hd
    rw [hy,map_mul,map_natCast,mul_assoc]
    exact J.phase_by_budget le_rfl (hneg.vanish.mul_left _) (old_product he y hneg.ok)
  have h := ((he₀.mul hq).free).mul (hz.extended he hneg)
  rw [mul_assoc _ (D.atom true (Signal.rename e (x^p-z) * -(η^p))),
    ← D.atom_add _ (hneg.vanish.mul_left _) (hneg.vanish.mul_left _), ← add_mul, ← map_add,
    sub_add_cancel, map_pow, mul_neg, ← mul_pow, mul_assoc (D.atom false _),
    D.atom_neg true (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  simpa using h

end Rated

end Comparison

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
