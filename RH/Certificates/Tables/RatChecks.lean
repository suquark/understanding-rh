module
public import RH.Certificates.Tables.RatKernel
public import RH.Prices.Places.Extension.PrimeBase

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith

namespace Certified.RationalRead

/-- The signed logarithmic exponent of a nonzero input. The zero case is
always checked separately. -/
def digits (p : ℕ) (x : ℚ) : ℤ := -padicValRat p x
def small (p : ℕ) (x : ℚ) : Bool := decide (digits p x ≤ 0)

variable {S X Y K : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

def live (z : X → ℚ) : Bool := decide (∃ x, z x ≠ 0)

/-- A comparison uses the largest *absolute value*, hence the largest signed exponent.
The chosen entry has to be nonzero. -/
def maximum (p : ℕ) (z : X → ℚ) (x : X) : Bool :=
  decide (z x ≠ 0 ∧ ∀ i, z i ≠ 0 → digits p (z i) ≤ digits p (z x))

variable (w : ℚ ≃+* K) (v : FinPlace K)
omit [NumberField K] in
lemma live_iff (z : X → ℚ) : live z = true ↔ w ∘ z ≠ 0 := by
  simp only [live,decide_eq_true_eq,Function.ne_iff,Pi.zero_apply,Function.comp_apply,Ne,map_eq_zero]

lemma reading (x : ℚ) :
    v.reading (w x) = if x = 0 then 0 else WithZero.exp (digits v.resPrime.val x) := by
  let : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have eq : v.decode (w x) = x := by
    simp
  rw [FinPlace.on_fraction,eq]
  rfl

lemma exp_eq {x : ℚ} (h : x ≠ 0) :
    WithZero.log (v.reading (w x)) = digits v.resPrime.val x := by
  rw [reading,ite_eq_right h,WithZero.log_exp]

lemma small_iff (x : ℚ) :
    small v.resPrime.val x = true ↔ v.reading (w x) ≤ 1 := by
  rw [reading]
  by_cases h : x = 0 <;> simp [h,small,digits]

lemma maximum_iff (z : X → ℚ) (x : X) :
    maximum v.resPrime.val z x = true ↔
      w (z x) ≠ 0 ∧ ∀ i, v.reading (w (z i)) ≤ v.reading (w (z x)) := by
  by_cases hz : z x = 0
  · simp [maximum,hz]
  simp only [maximum,decide_eq_true_eq,reading,Ne, map_eq_zero, hz,
    not_false_eq_true,true_and]
  exact forall_congr' fun i => by by_cases h : z i = 0 <;> simp [h]

namespace Kernel
def safe (u : Kernel S X Y) (p : ℕ) : Bool := decide (∀ i, small p (u.entry i) = true)

def test (u : Kernel S X Y) (a : S → X → X → Bool) (b : S → Y → Y → Bool)
    (z : X → ℚ) (y : Y → ℚ) (p : ℕ) : Bool :=
  u.check a b z y && u.safe p

theorem safe_iff (u : Kernel S X Y) :
    u.safe v.resPrime.val = true ↔ ∀ i, v.reading (w (u.entry i)) ≤ 1 := by
  simp only [safe,decide_eq_true_eq,small_iff w v]

end Kernel

theorem at_kernel_iff (L : Layout S X) (M : Layout S Y)
    (z : X → ℚ) (y : Y → ℚ)
    (a : S → X → X → Bool) (b : S → Y → Y → Bool)
    (ha : ∀ s i j, a s i j = true ↔ L.rel s i j)
    (hb : ∀ s i j, b s i j = true ↔ M.rel s i j) :
    (∃ f : X × Y → K, (L.prod M).Pure f ∧ (∀ i, v.reading (f i) ≤ 1) ∧
      ∀ j, w (y j) = ∑ i, w (z i) * f (i,j)) ↔
    ∃ u : Kernel S X Y, u.test a b z y v.resPrime.val = true := by
  simp only [Kernel.test,Bool.and_eq_true,Kernel.safe_iff w v,Kernel.check_iff w L M a b ha hb]
  constructor
  · rintro ⟨f,h,small,eq⟩
    obtain ⟨u,ok,rfl⟩ := Kernel.complete w L M a b ha hb f h
    exact ⟨u,⟨(u.local_iff L M a b ha hb).mp ok,eq⟩,small⟩
  rintro ⟨u,⟨loc,eq⟩,small⟩
  exact ⟨_,u.pure w L M a b ha hb ((u.local_iff L M a b ha hb).mpr loc),small,eq⟩

end Certified.RationalRead
end
