import Supplement.Sector.TicketShapes
import RH.Bounds.PrimePowers.Readout.WireSum

/-! Use one denominator for all sites, intercepts and crossing points.
The largest printed right endpoint of each signal bounds every cutoff
needed to read it. These numbers do not depend on the scale request. -/
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open UniformDigits UniformDigits.Whole.End UniformDigits.BinaryCompute UniformDigits.BinomialRead

namespace TicketAmounts

def exponent (D : ℕ) (x : ℚ) : ℕ := x.num.natAbs * (D/x.den)

lemma clears {D : ℕ} {x : ℚ} (hx : 0 < x) (hd : x.den ∣ D) :
    (D:ℝ)*(x:ℝ) = exponent D x := by
  have pos : 0 < x.num := Rat.num_pos.mpr hx
  have he : (x.num.natAbs:ℝ) = x.num := by
    rw [Nat.cast_natAbs,abs_of_pos pos]
  have ed : ((D/x.den:ℕ):ℝ)*x.den = D := by exact_mod_cast Nat.div_mul_cancel hd
  rw [exponent,Nat.cast_mul,he,Rat.cast_def x,← mul_div_assoc,
    div_eq_iff (Nat.cast_pos.mpr x.den_pos : 0 < (x.den:ℝ)).ne',mul_assoc,ed,mul_comm]

variable (v : Params) (n : ℕ) (T : Restart.Table)

def denominator (H : ℕ) : ℕ := 2^(H+6)

lemma den_pos (H : ℕ) : 0 < denominator H := by unfold denominator; positivity

def ceiling (i : BinaryAngles.Idx v n) : ℕ :=
  Finset.univ.sup fun z => ⌈top v n T i z⌉₊

def cap (w : ℕ) : ℕ :=
  1 + ((∑ i : BinaryAngles.Idx v n, (atPosition v i.1).e *
    (((cells v n T i).card+1) * (1 + (32*v.m+v.m^10)*ceiling v n T i))) + n*w)

lemma cap_pos (w : ℕ) : 0 < cap v n T w := Nat.add_pos_left Nat.one_pos _

/-- The interval exponent H fixes the layers. The request changes only
the logarithmic base used for the two degree scores and the reference. -/
structure LayerScale where
  H : ℕ
  request : ℕ

def minimumA (H w : ℕ) : ℕ := cap v n T w * denominator H
def A (s : LayerScale) (w : ℕ) := max (minimumA v n T s.H w) s.request
def u (s : LayerScale) (w : ℕ) : ℚ := 1 + 1 / (A v n T s w:ℚ)

lemma A_zero (H w : ℕ) : A v n T ⟨H,0⟩ w = minimumA v n T H w :=
  max_eq_left (Nat.zero_le _)

lemma A_exact (H w request : ℕ) (h : minimumA v n T H w ≤ request) :
    A v n T ⟨H,request⟩ w = request := max_eq_right h

lemma A_pos (s : LayerScale) (w : ℕ) : 0 < A v n T s w :=
  (Nat.mul_pos (cap_pos v n T w) (den_pos s.H)).trans_le (le_max_left ..)
lemma u_gt (s : LayerScale) (w : ℕ) : 1 < u v n T s w :=
  lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_pos.mpr (A_pos v n T s w)))

noncomputable def k (s : LayerScale) (w : ℕ) : ℝ :=
  ExactAmounts.temp (denominator s.H) (u v n T s w)

theorem positive (s : LayerScale) (w : ℕ) : 0 < k v n T s w :=
  ExactAmounts.temp_pos (den_pos s.H) (u_gt v n T s w)

lemma temperature_gt (s : LayerScale) (w : ℕ) :
    (A v n T s w : ℝ) / denominator s.H < k v n T s w :=
  ExactAmounts.temp_gt (A_pos v n T s w) (den_pos s.H)

/-- A threshold can be fixed before requesting any sectors. -/
theorem above (H w : ℕ) (B : ℝ) :
    ∃ m : ℕ, ∀ request ≥ m,
      A v n T ⟨H,request⟩ w = request ∧ B < k v n T ⟨H,request⟩ w := by
  obtain ⟨m,hm⟩ := exists_nat_gt (B * denominator H)
  refine ⟨max (minimumA v n T H w) m, fun request h => ?_⟩
  have eq := A_exact v n T H w request ((le_max_left ..).trans h)
  refine ⟨eq, lt_trans ?_ (temperature_gt v n T ⟨H,request⟩ w)⟩
  rw [eq, lt_div_iff₀ (Nat.cast_pos.mpr (den_pos H))]
  exact hm.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans h))

variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer)

include ht in
private lemma endpoint_le (i : BinaryAngles.Idx v n) :
    finSup (Single.plan v n reg i).R ≤ ceiling v n T i := by
  refine finSup_le fun z => ?_
  obtain ⟨k,rfl⟩ := (cellEquiv v n T reg ht i).surjective z
  rw [← top_eq]
  have h : top v n T i k ≤ (ceiling v n T i : ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.le_sup (f:=fun z => ⌈top v n T i z⌉₊)
      (Finset.mem_univ k)))
  exact_mod_cast h

include ht in
lemma fee_bound (w : ℕ) :
    (∑ i, ((Single.plan v n reg i).e:ℝ) * (Single.plan v n reg i).limit) + (n:ℝ)*w
      ≤ cap v n T w := by
  unfold cap
  push_cast
  refine le_trans (add_le_add ?_ le_rfl) (le_add_of_nonneg_left zero_le_one)
  apply Finset.sum_le_sum
  intro i _
  have cnt : (Single.plan v n reg i).B.card = (cells v n T i).card := by
    simpa only [Intervals.Key,Fintype.card_coe,Band.card] using
      (Fintype.card_congr (cellEquiv v n T reg ht i)).symm
  rw [Intervals.limit,cnt]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Nat.cast_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (endpoint_le v n T reg ht i)
    (Single.plan v n reg i).Vpos.le)

include ht in
theorem large (s : LayerScale) (w : ℕ) :
    (∑ i, ((Single.plan v n reg i).e:ℝ) * (Single.plan v n reg i).limit) + (n:ℝ)*w
      ≤ k v n T s w := by
  refine (fee_bound v n T reg ht w).trans (le_trans ?_ (temperature_gt v n T s w).le)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (den_pos s.H)), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (le_max_left (minimumA v n T s.H w) s.request)

end TicketAmounts
