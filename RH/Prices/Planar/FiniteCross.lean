module
public import RH.Prices.Planar.Rounding

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter ShortFit Unfixed
open scoped Classical
noncomputable section
namespace FiniteRoutes

variable {K S : Type} [Field K] {F : Filter (Row K S)}

/-- A bounded set of weights, including the axes. -/
def Cross (d : Distance S) (H ε : ℝ) (x y z w p q m n : S) : Prop :=
  ∀ ⦃t u v r : ℝ⦄,
    t ∈ Set.Icc 0 (2*H) → u ∈ Set.Icc 0 (2*H) →
    v ∈ Set.Icc 0 (4*H) → r ∈ Set.Icc 0 (4*H) →
    2*(t^2+u^2) ≤ v^2+r^2 →
    t*d x y + u*d z w ≤
      max (cost d x y z w p q t u v) (cost d x y w z m n t u r) + ε

/-- The finite list depends only on the distance bound, one label
bound and the precision. All four weights may then depend on the row. -/
theorem finite_cross [Fintype S] (law : Sheet F id) {H C N ε : ℝ} (nn : 0 ≤ H)
    (cap : ∀ᶠ s in F, ∀ i j, distTable s i j ≤ H)
    (price : ∀ᶠ s in F, sumCost K S s ≤ C)
    (hp : 0 < N) (precision : 19*H+C ≤ N*ε)
    (x y z w p q m n : S) :
    ∀ᶠ s in F, Cross (distTable s) H ε x y z w p q m n := by
  let J := Finset.Iic (⌊N*(4*H)⌋₊+3)
  let test (a b c e : ℕ) (s : Row K S) := 0 < a → 0 < b → 0 < c → 0 < e →
    2*(a^2+b^2) ≤ c^2+e^2 →
    ((a:ℝ)-1)*distTable s x y + ((b:ℝ)-1)*distTable s z w ≤
      max (cost (distTable s) x y z w p q (a+2) (b+2) (c+2))
        (cost (distTable s) x y w z m n (a+2) (b+2) (e+2)) + sumCost K S s
  have all (a b c e : ℕ) : ∀ᶠ s in F, test a b c e s := by
    by_cases ok : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ 2*(a^2+b^2) ≤ c^2+e^2
    · obtain ⟨ha,hb,hc,he,sz⟩ := ok
      exact (integer_bound law x y z w p q m n a b c e ha hb hc he sz).mono
        fun _ h _ _ _ _ _ => h
    · exact Eventually.of_forall fun _ ha hb hc he sz => (ok ⟨ha,hb,hc,he,sz⟩).elim
  have enter {t : ℝ} (ht : t ≤ 2*H) : outer N t ∈ J := by
    have le := Nat.floor_mono (mul_le_mul_of_nonneg_left (show t ≤ 4*H by linarith) hp.le)
    exact Finset.mem_Iic.mpr (Nat.add_le_add le (by decide : 1 ≤ (3:ℕ)))
  have enter' {v : ℝ} (hv : v ≤ 4*H) : inner N v ∈ J := by
    have le := Nat.floor_mono (mul_le_mul_of_nonneg_left hv hp.le)
    exact Finset.mem_Iic.mpr (Nat.add_le_add_right le 3)
  filter_upwards [pseudo law,cap,price,
    (eventually_all_finset J).mpr fun a _ => (eventually_all_finset J).mpr fun b _ =>
    (eventually_all_finset J).mpr fun c _ => (eventually_all_finset J).mpr fun e _ => all a b c e]
    with s ps h l rows
  intro t u v r ht hu hv hr size
  have use := rows _ (enter ht.2) _ (enter hu.2) _ (enter' hv.2) _ (enter' hr.2)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
    (rounded_area hp.le ht.1 hu.1 hv.1 hr.1 size)
  have a := inner_cost ps h x y z w p q hp.le ht.1 hu.1 hv.1
  have b := inner_cost ps h x y w z m n hp.le ht.1 hu.1 hr.1
  have z1 := (outer_cost ps h x y z w N t u).trans (use.trans (add_le_add (max_le_max a b) l))
  rw [max_add_add_right,← mul_max_of_nonneg _ _ hp.le] at z1
  apply le_of_mul_le_mul_left _ hp
  linarith only [z1,precision]

end FiniteRoutes
