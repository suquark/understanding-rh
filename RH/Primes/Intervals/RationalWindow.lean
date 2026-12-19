import RH.Primes.Intervals.WindowSpan
import RH.Analysis.Windows.RationalBound
import RH.Bounds.PrimePowers.High.Places

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
open Finset NumberField Real Filter Topology Activation.High
variable {q ell : ℕ} {P : ScaleParams}

/-- The same period must work on every phase. Modulo 1 both prime tests are unconditional. -/
def single (q m ell : ℕ) (A B : Table) (j : ℕ) : Bool :=
  let l := lo ell j
  let D := A ∪ B
  let Y := limit D l
  decide (∀ y ∈ samples D l (hi ell j),
    Accept q m (ratio B) (hits A Y y) (hits B Y y))

private lemma mono {S T : Bag} (h : S ⊆ T) :
    (∑ p ∈ S, dLog p) ≤ ∑ p ∈ T, dLog p :=
  sum_le_sum_of_subset_of_nonneg h (fun p _ _ => (dLog_pos p).le)

/-- In increasing order, starting at J. The cutoff in the existence proof is never evaluated. -/
def first (J : ℕ) (test : ℕ → Bool) (ok : ∀ᶠ j in atTop, test j = true) :
    {j // J ≤ j ∧ test j = true ∧ ∀ k, J ≤ k → test k = true → j ≤ k} := by
  have e : ∃ r, test (J+r) = true := by
    obtain ⟨n,h⟩ := eventually_atTop.mp ok
    exact ⟨n,h _ (Nat.le_add_left _ _)⟩
  refine ⟨J + Nat.find e, Nat.le_add_right _ _, Nat.find_spec e, ?_⟩
  intro k hk h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  exact Nat.add_le_add_left (Nat.find_min' e h) _

theorem single_stops {m : ℕ} {I : Band}
    (margin : (m:ℝ) * (log q - I.logLength) < 1/4)
    (hq : 0 < q) (he : 1 < ell)
    {A B : Table} {G : Band} (hA : Prints A I) (hB : Prints B G) :
    ∀ᶠ j in atTop, single q m ell A B j = true := by
  let δ := (1/4 - (m:ℝ) * (log q - I.logLength)) / (m + 1)
  have pos : 0 < δ := div_pos (sub_pos.mpr margin) (by positivity)
  obtain ⟨a,ha,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    (rational_band I pos).and (rational_band G pos)
  have he' : 1 < (ell:ℝ) := by exact_mod_cast he
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt he').eventually
    (eventually_gt_atTop (2*(ell:ℝ)/a))] with j hj
  have hu : (hi ell j:ℝ) < a := by
    unfold hi
    push_cast
    rw [div_lt_iff₀ (by positivity), mul_comm a]
    exact (div_lt_iff₀ ha).mp hj
  have hp := (lo_lt he j).1
  simp only [single,decide_eq_true_eq]
  intro y hy
  obtain ⟨l,r⟩ := samples_mem hy
  obtain ⟨h,g⟩ := good (show (y:ℝ) ∈ Set.Ioo 0 a from
    ⟨Rat.cast_pos.mpr (hp.trans_le l),(Rat.cast_le.mpr r).trans_lt hu⟩)
  have lower {T : Table} {H : Band} (t : T ⊆ A ∪ B) (p : Prints T H) :
      H.primes y ⊆ hits T (limit (A ∪ B) (lo ell j)) y := by
    exact primes_sub hp l t p
  apply (balanced hq (ratio_log hB).1 _ _).1
  rw [(ratio_log hB).2]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (mono (lower subset_union_left hA))
    (Nat.cast_nonneg _)) (mono (lower subset_union_right hB)))
  unfold Band.weight at h g
  have eq : δ * (m + 1) = 1/4 - (m:ℝ) * (log q - I.logLength) :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m), g, eq]

/-- The selector is a total program on any list. It will search only
when the rational intervals define a legal band. Every generated call
satisfies this condition. -/
def lawful (D : Table) : Bool :=
  decide (∀ i ∈ D, 0 < i.1 ∧ i.1 < i.2 ∧
    ∀ j ∈ D, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1)

theorem lawful_iff (D : Table) : lawful D = true ↔ ∃ V : Band, Prints D V := by
  rw [lawful,decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨⟨D.image liftPair,?_,?_,?_⟩,rfl⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact Rat.cast_pos.mpr (h j hj).1
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact Rat.cast_lt.mpr (h j hj).2.1
    · intro x hx y hy ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact ((h i hi).2.2 _ hj (fun e => ne (congrArg _ e))).imp Rat.cast_le.mpr Rat.cast_le.mpr
  · rintro ⟨V,e⟩
    have mem (i) (hi : i ∈ D) : liftPair i ∈ V.intervals := e.symm ▸ mem_image_of_mem _ hi
    intro i hi
    refine ⟨Rat.cast_pos.mp (V.pos _ (mem i hi)), Rat.cast_lt.mp (V.lt _ (mem i hi)),?_⟩
    intro j hj ne
    have neq : liftPair i ≠ liftPair j := fun e => ne (ExactBands.lift_injective e)
    exact (V.separated _ (mem i hi) _ (mem j hj) neq).imp Rat.cast_le.mp Rat.cast_le.mp

/-- Proved once from the core test. Only J and the finite tables are
read by first. The convergence assertion is erased at execution. -/
def Wait (q m ell : ℕ) (A : Table) : Prop :=
  ∀ B, lawful B = true → ∀ᶠ j in atTop, single q m ell A B j = true

/-- The search only needs a lower bound on the logarithmic length of
the core. The other table may be any finite union of legal intervals. -/
theorem wait_of_length {m : ℕ} {I : Band}
    (hm : 4 ≤ m) (len : log q - 1 / (m : ℝ)^3 ≤ I.logLength)
    (hq : 0 < q) (he : 1 < ell)
    {A : Table} (hA : Prints A I) : Wait q m ell A := by
  intro B hB
  obtain ⟨G,eg⟩ := (lawful_iff B).mp hB
  refine single_stops ?_ hq he hA eg
  have four : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have pos : 0 < (m:ℝ) := by linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_comm.mp len) pos.le)
  field_simp
  nlinarith

theorem live (s : Scale q P) (hq : 0 < q) (he : 1 < ell)
    {A : Table} (hA : Prints A s.core) : Wait q s.m ell A := by
  refine wait_of_length ?_ s.regL.core_length hq he hA
  rw [s.m_eq]
  exact (Nat.pow_le_pow_left s.b_ge 2).trans
    (Nat.pow_le_pow_right s.b_pos ((by decide : 2 ≤ 100000).trans P.J_large))

def shiftAt (q m ell : ℕ) (A : Table) (u : ℚ) (ok : Wait q m ell A) : History.Select :=
  fun a J =>
    let B := inside a u
    if hb : lawful B = true then (first J _ (ok B hb)).val else J

lemma shiftAt_spec {m : ℕ} {A : Table} {u : ℚ} (ok : Wait q m ell A)
    (a : History.Roots) {V : Band} (h : Prints (inside a u) V) (J : ℕ) :
    let j := shiftAt q m ell A u ok a J
    J ≤ j ∧ single q m ell A (inside a u) j = true ∧
      ∀ k, J ≤ k → single q m ell A (inside a u) k = true → j ≤ k := by
  have hb := (lawful_iff _).mpr ⟨V,h⟩
  simp only [shiftAt,dite_eq_left hb]
  exact (first J _ (ok _ hb)).property

theorem single_joint (s : Scale q P) (hq : 0 < q) (he : 1 < ell)
    {n : ℕ} {A : Table} (hA : Prints A s.core) {u : ℚ} (hu : (u:ℝ) = (radius P).inner / 2) :
    GridJoint s (Module.finrank ℚ ℚ)
      n (log ell) (shiftAt q s.m ell A u (live s hq he hA)) := by
  rw [Module.finrank_self]
  intro a pos V source J
  let B := inside a u
  obtain ⟨G,hB⟩ := inner pos source hu
  let j := shiftAt q s.m ell A u (live s hq he hA) a J
  obtain ⟨le,pass,_⟩ := shiftAt_spec (live s hq he hA) a hB.1 J
  refine ⟨le,fun i x hx => ?_⟩
  obtain ⟨y,hy,hit⟩ := samples_range (covers_all _ he n i j hx) (lo_lt he j).2 (A ∪ B)
  have upper {T : Table} {H : Band} (t : T ⊆ A ∪ B) (p : Prints T H) :
      hits T (limit (A ∪ B) (lo ell j)) y ⊆ H.primes x := by
    exact hits_sub hit t p
  have incl : G.primes x ⊆ V.primes x :=
    fun _ hp => V.mem_primes.mpr (hB.2.1 (G.mem_primes.mp hp))
  simp only [single,decide_eq_true_eq] at pass
  have t := (balanced hq (ratio_log hB.1).1 _ _).2 (pass y hy)
  rw [(ratio_log hB.1).2] at t
  apply le_trans _ (t.trans (add_le_add (mul_le_mul_of_nonneg_left (mono (upper subset_union_left hA))
    (Nat.cast_nonneg _)) (mono ((upper subset_union_right hB.1).trans incl))))
  simp only [Nat.cast_one,div_one]
  linarith only [hB.2.2]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
