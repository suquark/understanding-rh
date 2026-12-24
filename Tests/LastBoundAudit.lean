import RH.Digits.Arithmetic.WeightBound
import RH.Digits.Tables.WeightTablePair

/-! Re-index the actual independent choices of the last physical row
and the terminal splits as (uβ, bβ, uα, bα). A concrete enumeration of
the full products may use another order. -/
namespace UniformDigits.Weight.Table
open BinaryCompute (Params degree)
open Budget (T F N Tfinal)

def ends (v : Params) (j : ℕ) :
    Choice v j × Pair.Finals v ≃
    Fin (2*T v (j+1)*F v) × Fin (2*N v 0) ×
    Fin (2*Tfinal v 1*N v 1) × Fin (2*N v 0) :=
  ⟨fun a => (a.1,a.2.1.1,a.2.2,a.2.1.2),
   fun p => (p.1,(p.2.1,p.2.2.2),p.2.2.1),fun _ => rfl,fun _ => rfl⟩

/-- A prefix of length j is stored as exactly j integers. The next slot is zero. -/
theorem prefix_length (v : Params) (j : ℕ) (i : State v j) :
    (stageInput v j i).pieces.length = j ∧ (stageInput v j i).pick j = 0 := by
  simp [stageInput,OneCompute.Input.pick]

/-- Appending one row adds exactly one freely chosen integer. -/
theorem step_count (v : Params) (j : ℕ) :
    Nat.card (History v (j+1)) = Nat.card (History v j) * (2*T v (j+1)*F v) := by
  rw [Nat.card_congr (splitHistory v j),Nat.card_prod]
  exact congrArg (Nat.card (History v j) * ·) (Nat.card_fin (2*T v (j+1)*F v))

/-- The first upper piece is stored at the final row index, while the
first lower piece is the third label in the independent terminal data. -/
theorem end_value (v : Params) (i : Pair.All v) (j : ℕ) (h : j+1 = degree v) :
    Program.e v (Pair.input v i) (Pair.fan v i) =
      ((i.2.1 ⟨j,by omega⟩).val : ℤ) - i.2.2.2.val := by
  change ((stageInput v (degree v) (Pair.prev v i)).pick (degree v - 1) : ℤ)
    - i.2.2.2.val = _
  rw [show degree v - 1 = j by omega]
  exact congrArg (fun a : ℕ => (a : ℤ) - i.2.2.2.val)
    (pick_eq v (degree v) (Pair.prev v i) (by omega : j < degree v))

#print axioms prefix_length
#print axioms step_count
#print axioms end_value
#print axioms ends
end UniformDigits.Weight.Table


/-! Check the last row together with the three independent labels
in Pair.Finals. The counts below are per fixed history before this row. -/
namespace UniformDigits.Weight.Table
open BinaryCompute (Params degree)
open Budget (T F N Tfinal Cstar G)

theorem terminal_choices (v : Params) (j : ℕ) (e : j + 1 = degree v) :
    Nat.card (Choice v j × Pair.Finals v) =
      16 * (T v (degree v))^2 * (F v)^2 * (N v 0)^2 := by
  rw [Nat.card_congr (ends v j)]
  simp only [Nat.card_prod, Nat.card_fin, e, show N v 1 = F v from rfl,
    show Tfinal v 1 = T v (degree v) from rfl]
  ring

/-- Restore the arbitrary prefix to recover the size of the actual pair domain. -/
theorem complete_count (v : Params) (j : ℕ) (e : j+1 = degree v) :
    Nat.card (Pair.D v) = Nat.card (History v j) *
      (16 * (T v (degree v))^2 * (F v)^2 * (N v 0)^2) := by
  rw [← terminal_choices v j e]
  change Nat.card (History v (degree v) × Pair.Finals v) = _
  rw [← e,Nat.card_prod,Nat.card_congr (splitHistory v j)]
  simp only [Nat.card_prod,Nat.mul_assoc]

#print axioms complete_count

/-- The last two independent choices use exactly the reduced height.
Scaling it back by Γ^(h-1) recovers the former input bound. -/
theorem scalar_height (v : Params) :
    T v (degree v) = Cstar v ^ degree v * G v ^ (degree v - (v.h-1)) ∧
    T v (degree v) * G v ^ (v.h-1) = (Cstar v * G v)^degree v := by
  refine ⟨Budget.terminal v,?_⟩
  have h : v.h-1 ≤ degree v := (Nat.sub_le ..).trans (v.h_le_m.trans v.row_bounds.1)
  rw [(show T v (degree v) = _ from Budget.terminal v),mul_assoc,mul_pow]
  exact congrArg (Cstar v ^ degree v * ·) (pow_sub_mul_pow (G v) h)

/-- Both final ranges contract, while the two choices on xy stay unchanged. -/
theorem scalar_count (v : Params) (j : ℕ) (e : j+1 = degree v) :
    Nat.card (Choice v j × Pair.Finals v) * (G v ^ (v.h-1))^2 =
      16 * ((Cstar v * G v)^degree v)^2 * (F v)^2 * (N v 0)^2 := by
  rw [terminal_choices v j e,← (scalar_height v).2]
  ring

/-- Check the actual input to the final row, the exponent in its
denominator and both independent ranges against one budget. -/
theorem scalar_bounds (v : Params) (w : OneCompute.Input) (hq : w.A < v.Q)
    (hp : Budget.Picks v w) :
    (Program.input v w (degree v)).natAbs ≤ Cstar v ^ degree v * G v ^ (degree v-(v.h-1)) ∧
    (2:ℕ) ^ Program.expo v = G v ^ degree v ∧
    2 * T v (degree v) * F v < (G v ^ degree v)*2^(v.u/16) ∧
    ∀ n ≤ degree v, T v n ≤ 2^v.Qrow := by
  have pos : 0 < degree v := v.m_pos.trans_le v.row_bounds.1
  refine ⟨(Budget.input_height v w hq hp pos le_rfl).trans_eq
    (scalar_height v).1, Budget.den_nat v, ?_, fun n hn => Budget.T_le v hn⟩
  have cap := Budget.second_cap v
  rw [Budget.den_nat] at cap
  exact cap

/-- The nested labels used the factors 6TF² and 6N² in the last two positions. -/
theorem nested_ratio (v : Params) (j : ℕ) (e : j + 1 = degree v) :
    144 * (T v (degree v))^2 * (F v)^3 * (N v 0)^3 =
      9 * F v * N v 0 * Nat.card (Choice v j × Pair.Finals v) := by
  rw [terminal_choices v j e]
  ring

/-- Change just the input bound on the product side. Each of its two
choices has this factor, regardless of the order of the four choices. -/
abbrev withProductBound (v : Params) (j t : ℕ) :=
  Choice v j × Triple.Choice t (N v 0) × Fin (2 * Tfinal v 1 * N v 1)

theorem product_bound_count (v : Params) (j t : ℕ) :
    Nat.card (withProductBound v j t) =
      Nat.card (Choice v j × Pair.Finals v) * t^2 := by
  simp only [withProductBound, Pair.Finals, Triple.Choice, Pair.L, Pair.T,
    Nat.card_prod, Nat.card_fin, show Tfinal v 0 = 1 from rfl]
  ring

/-- This is the product height used before moving the division past both cuts. -/
def earlierBound (v : Params) := if v.h = v.m then 1 else Cstar v ^ (v.m+2)

theorem short_count (v : Params) (j : ℕ) (hh : v.h < v.m) :
    Nat.card (withProductBound v j (earlierBound v)) =
      Nat.card (Choice v j × Pair.Finals v) * Cstar v ^ (2*(v.m+2)) := by
  rw [product_bound_count, earlierBound, ite_eq_right hh.ne, ← pow_mul,
    Nat.mul_comm (v.m+2) 2]

theorem long_count (v : Params) (j : ℕ) (hh : v.h = v.m) :
    Nat.card (withProductBound v j (earlierBound v)) =
      Nat.card (Choice v j × Pair.Finals v) := by
  rw [product_bound_count, earlierBound, ite_eq_left hh, one_pow, mul_one]

#print axioms scalar_height
#print axioms scalar_count
#print axioms scalar_bounds
#print axioms Budget.source_bound
#print axioms Budget.delta_bound
#print axioms Budget.terminal_bound
#print axioms Budget.T_le
#print axioms Budget.program_legal
#print axioms terminal_choices
#print axioms nested_ratio
#print axioms product_bound_count
#print axioms short_count
#print axioms long_count
#print axioms Budget.second_cap
#print axioms Budget.value_bound
#print axioms Budget.z_le
end UniformDigits.Weight.Table
