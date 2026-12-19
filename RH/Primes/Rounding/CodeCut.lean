module
public import RH.Finite.Bisection

public import RH.Primes.Rounding.Mesh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Construct the logarithmic mesh before selecting any sample. The
exponentials of all left endpoints have one common denominator, and
all numerators are congruent to one modulo D. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Real OAI.NumberTheory.FiniteCut

/-- The numerator of each mark is D times this index plus one. -/
@[expose] public noncomputable def cutIndex (D M : ℕ) (x : ℝ) : ℕ :=
  ⌊(exp x * ((D:ℝ)*M + 1) - 1) / (D:ℝ)⌋₊

/-- A test with integers only. The logarithmic grid floor needs no comparison
between an approximation to a real number and an exact integer. -/
public theorem le_cutIndex {q D M N : ℕ} (hq : 1 < q) (hD : 0 < D)
    (hN : 0 < N) (i a : ℕ) :
    a ≤ cutIndex D M ((i:ℝ) * (log q / N)) ↔
      (D*a+1)^N ≤ q^i * (D*M+1)^N := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  let x := (i:ℝ) * (log q / N)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (div_nonneg (log_pos hq').le (by positivity))
  have hpos : 0 ≤ (exp x * ((D:ℝ)*M+1) - 1) / (D:ℝ) :=
    div_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (one_le_exp hx)
      (le_add_of_nonneg_left (by positivity)))) hp.le
  have hpow : exp x ^ N = (q:ℝ)^i := by
    rw [← exp_nat_mul,show (N:ℝ)*x = (i:ℝ)*log q by unfold x; field_simp,
      exp_nat_mul, exp_log (lt_trans zero_lt_one hq')]
  rw [cutIndex, Nat.le_floor_iff hpos, le_div_iff₀' hp, le_sub_iff_add_le,
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hN.ne', mul_pow, hpow]
  exact_mod_cast Iff.rfl

@[expose] public def mark (q N D M i : ℕ) : ℕ :=
  let u := q*(D*M+1)
  let rhs := q^i * (D*M+1)^N
  bisect (fun a => (D*a+1)^N ≤ rhs) u (u.log2+1) 0

public theorem mark_scan (q N D M i : ℕ) :
    mark q N D M i =
      Nat.findGreatest (fun a => (D*a+1)^N ≤ q^i * (D*M+1)^N) (q*(D*M+1)) := by
  exact bisect_eq _ _ fun _ _ h hp =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) 1) _).trans hp

public theorem mark_eq {q D M N i : ℕ} (hq : 1 < q) (hD : 0 < D)
    (hN : 0 < N) (hi : i ≤ N) :
    mark q N D M i = cutIndex D M (i*(log q / N)) := by
  rw [mark_scan]
  let k := cutIndex D M (i*(log q / N))
  have hk := (le_cutIndex (M:=M) hq hD hN i k).mp le_rfl
  have hkn : D*k+1 ≤ q*(D*M+1) := by
    rw [← pow_le_pow_iff_left₀ (by omega : 0 ≤ D*k+1) (Nat.zero_le _) hN.ne', mul_pow]
    exact hk.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi))
  have h : k ≤ q*(D*M+1) := (Nat.le_mul_of_pos_left k hD).trans ((Nat.le_succ _).trans hkn)
  exact le_antisymm ((le_cutIndex hq hD hN i _).mpr (Nat.findGreatest_spec (P:=fun a => (D*a+1)^N ≤ q^i * (D*M+1)^N) h hk))
    (Nat.le_findGreatest (P:=fun a => (D*a+1)^N ≤ q^i * (D*M+1)^N) h hk)

/-- A single specified set of cut values on indices 0,...,N-1. The last
one, with index N, is already determined by Mesh.last. -/
@[expose] public def Mesh.Fixed {q N : ℕ} (g : Mesh (log q) N) (D M : ℕ) : Prop :=
  ∀ i : Fin N, exp (g.cut i.val) * ((D:ℝ)*M + 1) =
    (D:ℝ) * mark q N D M i.val + 1

public theorem Mesh.Fixed.codes {q N D M : ℕ} {g : Mesh (log q) N} (h : g.Fixed D M) :
    ∀ i : Fin N, ∃ a : ℕ, exp (g.cut i.val) * ((D:ℝ) * M + 1) = (D:ℝ) * a + 1 :=
  fun i => ⟨_,h i⟩

/-- Round down in the original scale on the arithmetic progression
`(Da + 1)/(DM + 1)`. Its step is at most `1/M`, which also controls
the logarithmic error since the rounded value is at least one. -/
private theorem cut_at {D M : ℕ} (hD : 0 < D) (hM : 0 < M)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ z : ℝ, (0 ≤ z ∧ z ≤ x ∧ x ≤ z + 1/(M:ℝ)) ∧
      exp z * ((D:ℝ) * (M:ℝ) + 1) = (D:ℝ) * cutIndex D M x + 1 := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let C := (D:ℝ) * (M:ℝ) + 1
  have hc : 0 < C := by unfold C; positivity
  let u := (exp x * C - 1) / (D:ℝ)
  have hmu : (M:ℝ) ≤ u := by
    apply (le_div_iff₀' hd).mpr
    rw [le_sub_iff_add_le]
    exact le_mul_of_one_le_left hc.le (one_le_exp hx)
  let a := ⌊u⌋₊
  let y := ((D:ℝ) * a + 1) / C
  have one : 1 ≤ y := by
    rw [le_div_iff₀ hc,one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_floor hmu)) hd.le) _
  have yp : 0 < y := zero_lt_one.trans_le one
  have hu : (D:ℝ) * a ≤ exp x * C - 1 :=
    (le_div_iff₀' hd).mp (Nat.floor_le (hm.le.trans hmu))
  have hy : y ≤ exp x := (div_le_iff₀ hc).mpr (le_sub_iff_add_le.mp hu)
  have err : exp x ≤ y + 1 / (M:ℝ) := by
    have hf : exp x * C - 1 < (D:ℝ) * ((a:ℝ) + 1) :=
      (div_lt_iff₀' hd).mp (Nat.lt_floor_add_one u)
    have step : (D:ℝ) / C ≤ 1/(M:ℝ) := by
      rw [div_le_div_iff₀ hc hm,one_mul]
      exact le_add_of_nonneg_right zero_le_one
    apply le_trans _ (add_le_add_right step y)
    unfold y
    rw [← add_div,le_div_iff₀ hc]
    linarith
  refine ⟨log y, ⟨log_nonneg one, (log_le_iff_le_exp yp).mpr hy, ?_⟩, ?_⟩
  · rw [← exp_le_exp,exp_add,exp_log yp]
    apply err.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) yp.le)
    rw [mul_add,mul_one,add_comm]
    exact add_le_add_left (le_mul_of_one_le_left (by positivity) one) _
  · rw [exp_log yp]
    exact div_mul_cancel₀ _ hc.ne'

/-- Congruence-coded mesh. No test points or row weights enter its definition. -/
private theorem mesh_aux {B : ℝ} {N D M : ℕ} (hB : 0 < B) (hN : 0 < N)
    (hD : 0 < D) (hM : 0 < M) (hgap : 4 / (M:ℝ) ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, exp (g.cut i.val) * ((D:ℝ)*M + 1) =
      (D:ℝ) * cutIndex D M (i.val*(B/N)) + 1 := by
  let d := B / N
  have hd : 0 < d := by unfold d; positivity
  have gap : 4 * (1/(M:ℝ)) ≤ d := by rwa [← mul_div_assoc,mul_one]
  choose z hz ha using fun i : ℕ => cut_at hD hM (show 0 ≤ (i:ℝ)*d by positivity)
  let c := fun i : ℕ => if i < N then z i else B
  have err (i : ℕ) (hi : i ≤ N) : c i ≤ (i:ℝ) * d ∧ (i:ℝ) * d ≤ c i + 1/(M:ℝ) := by
    rcases hi.lt_or_eq with lt | rfl
    · rw [show c i = z i from ite_eq_left lt]
      exact (hz i).2
    · unfold c d
      rw [ite_eq_right (lt_irrefl _),mul_div_cancel₀ _ (by positivity)]
      exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  have hw (i : Fin N) : c (i.val + 1) - c i.val ∈ Set.Icc (d/2) (2*d) := by
    have lo := err i.val i.isLt.le
    have hi := err (i.val+1) i.isLt
    rw [Nat.cast_add,Nat.cast_one] at hi
    constructor <;> linarith only [gap,lo.1,lo.2,hi.1,hi.2,hd]
  have mono : Monotone c := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases h : i < N
    · exact sub_nonneg.mp ((half_pos hd).le.trans (hw ⟨i,h⟩).1)
    · simp [c,h,show ¬ i + 1 < N by omega]
  have h0 : c 0 = 0 := by
    rw [show c 0 = z 0 from ite_eq_left hN]
    exact le_antisymm (by simpa using (hz 0).2.1) (hz 0).1
  refine ⟨⟨hB,hN,c,h0,ite_eq_right (lt_irrefl _),mono,hw⟩,fun i => ?_⟩
  simpa only [c,ite_eq_left i.isLt] using ha i.val

public theorem code_mesh {q N D M : ℕ} (hq : 1 < (q:ℝ)) (hN : 0 < N)
    (hD : 0 < D) (hM : 0 < M) (hgap : 4 / (M:ℝ) ≤ log q / N) :
    ∃ g : Mesh (log q) N, g.Fixed D M := by
  obtain ⟨g,hg⟩ := mesh_aux (log_pos hq) hN hD hM hgap
  refine ⟨g,fun i => ?_⟩
  rw [mark_eq (by exact_mod_cast hq) hD hN i.isLt.le]
  exact hg i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
