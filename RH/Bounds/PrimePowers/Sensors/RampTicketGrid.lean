import RH.Bounds.PrimePowers.Sensors.RampTicketShape
import RH.Bounds.PrimePowers.Transfer.RampGeoGrid

/-! Form the union at a single node and give the main list order m.
An auxiliary prime has order one there, even if it has order m at
another node. The union over nodes is used only for the column set. -/

noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation Primes
open NumberField Real Disk.Binary Disk.Binary.Sensor
open RampBand (seed seed_pos)
open scoped Classical
namespace RampTicket

variable (J t : ℕ) {ρ : ℝ} {w H : ℕ} {core B : Band}

def spacing (ρ : ℝ) (w H : ℕ) := cut w H * tolerance J t ρ / 2

def count (ρ : ℝ) (w H : ℕ) : ℕ :=
  ⌈(seed H - cut w H) / spacing J t ρ w H⌉₊

variable {J t}

def scan {ρ : ℝ} (i : Fin (count J t ρ w H + 1)) :=
  min (seed H) (cut w H + i.val * spacing J t ρ w H)

theorem scan_mem (hr : 0 < ρ) (i : Fin (count J t ρ w H + 1)) :
    scan i ∈ Set.Icc (cut w H) (seed H) := by
  have lo := cut_pos w H
  have hi : 32 * cut w H ≤ seed H := (shape w H).room
  have eps := tolerance_pos J t hr
  exact ⟨le_min (by linarith only [lo,hi])
    (le_add_of_nonneg_right (by unfold spacing; positivity)),min_le_left ..⟩

lemma last_sample (hr : 0 < ρ) :
    scan (Fin.last (count J t ρ w H)) = seed H := by
  have h : 0 < spacing J t ρ w H :=
    half_pos (mul_pos (cut_pos _ _) (tolerance_pos J t hr))
  apply min_eq_left
  rw [Fin.val_last,← sub_le_iff_le_add']
  exact (div_le_iff₀ h).mp (Nat.le_ceil _)

def samples (hr : 0 < ρ) :
    Gain.Bend.Mesh (count J t ρ w H) (cut w H) (factor J t ρ * seed H) (tolerance J t ρ) where
  node i := scan i
  low i := (scan_mem hr i).1
  upper i := (scan_mem hr i).2.trans_eq (last_sample hr).symm
  distinct i hi := by
    rw [last_sample hr]
    have h : 0 < spacing J t ρ w H :=
      half_pos (mul_pos (cut_pos _ _) (tolerance_pos J t hr))
    have he : i.val < count J t ρ w H :=
      lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => hi (Fin.ext e))
    have less := (lt_div_iff₀ h).mp (Nat.lt_ceil.mp he)
    exact (min_le_right ..).trans_lt (by linarith only [less])
  last := by rw [last_sample hr]; exact le_mul_of_one_le_left (seed_pos _).le (factor_one _ _ hr)
  fill := by
    intro x hx
    change x ∈ Set.Icc (cut w H) (scan (Fin.last (count J t ρ w H))) at hx
    rw [last_sample hr] at hx
    let e := spacing J t ρ w H
    have he : 0 < e := half_pos (mul_pos (cut_pos _ _) (tolerance_pos J t hr))
    let j := ⌊(x-cut w H)/e⌋₊
    have h : (j:ℝ) ≤ (x-cut w H)/e := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) he.le)
    have hh : j ≤ count J t ρ w H := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      exact h.trans ((div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) he.le).trans (Nat.le_ceil _))
    have lo := (le_div_iff₀ he).mp h
    have hi : x - cut w H < (j+1:ℝ)*e := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
    refine ⟨⟨j,Nat.lt_succ_of_le hh⟩,?_⟩
    change |x - min (seed H) (cut w H + j*e)| ≤ e
    rw [min_eq_right (by linarith only [hx.2,lo] : cut w H + j*e ≤ seed H),abs_le]
    constructor <;> linarith only [he,lo,hi]
  right := by
    intro x hx
    change x ∈ Set.Icc (scan (Fin.last (count J t ρ w H))) _ at hx
    rw [last_sample hr] at hx
    rw [last_sample hr, abs_of_nonneg (sub_nonneg.mpr (log_le_log (seed_pos _) hx.1))]
    have k := log_le_log ((seed_pos _).trans_le hx.1) hx.2
    rw [log_mul (factor_pos _ _ hr).ne' (seed_pos _).ne'] at k
    have y := log_le_sub_one_of_pos (factor_pos J t hr)
    rw [factor,add_sub_cancel_left] at y
    change log (factor J t ρ) ≤ tolerance J t ρ / 2 at y
    linarith only [k,y,tolerance_pos J t hr]

namespace Step
variable (T : Step J t core B H)
def table (hr : 0 < ρ) :
    RampGeo.Grid (count J t ρ (m J t+extra) H) (cut (m J t+extra) H) (factor J t ρ * seed H) where
  ρ := tolerance J t ρ
  δ := cut (m J t+extra) H
  positive := tolerance_pos J t hr
  margin := cut_pos _ _
  mesh := samples hr
  selected i := core.primes (scan i) ∪ T.boost (scan i)
  order i p := if p ∈ core.primes (scan i) then m J t else 1

theorem crossing (hr : 0 < ρ) :
    let W := roof J t hr (m J t+extra) H
    let s := (T.table hr).mesh.node (Fin.last _)
    W.f s = W.g s := by
  intro W s
  have eq : s = seed H := last_sample hr
  rw [eq]
  let a := shape (m J t+extra) H
  have ht : tolerance J t ρ ≤ 1 := min_le_left ..
  refine (a.rise (tolerance_pos J t hr) ht _).trans ?_
  refine Eq.trans ?_ (a.fall (tolerance_pos J t hr) ht _).symm
  rw [show a.S = seed H from rfl,sub_self,mul_zero,add_zero]


theorem certified (hr : 0 < ρ) :
    (T.table hr).Certified (Gain.primeKeys (T.table hr).selected)
      ((↑(m J t+extra:ℕ):ℝ)*log 2 + 32) := by
  refine ⟨fun i => ?_,fun p i h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩⟩
  have x := scan_mem hr i
  have apart := T.separate _ x
  apply (T.mass _ x).trans_eq
  simp only [table,Finset.sum_union apart,Band.weight,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_)
    (Finset.sum_congr rfl fun p hp => ?_)
  · rw [ite_eq_left hp]
  · have hm : p ∉ core.primes (scan i) := fun h => Finset.disjoint_left.mp apart h hp
    rw [ite_eq_right hm,Nat.cast_one,one_mul]

end Step
end RampTicket
end
