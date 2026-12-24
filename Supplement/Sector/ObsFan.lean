import Supplement.Sector.ObsGrid

/-! The row angles, spacing and storage depend only on the position.
The two near endpoints convert each fixed fraction to a physical slope. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget UniformDigits

namespace TicketInput.RationalView
open Placed BinaryCompute Weight.Table
open BinaryChoice (layout)

variable (v : Params) (b : Bool) (k : Slot v)

def x₀ := if b then mark v ((Seed.firstRank v b k).val - 1)
  else -mark v (Seed.firstRank v b k).val
def x₁ := if b then mark v (Seed.firstRank v b k).val
  else -mark v ((Seed.firstRank v b k).val - 1)
def y₀ := if b then mark v ((Seed.lastRank v b k).val - 1)
  else -mark v (Seed.lastRank v b k).val
def y₁ := if b then mark v (Seed.lastRank v b k).val
  else -mark v ((Seed.lastRank v b k).val - 1)

private lemma endpoints (i : Rank v) (mid : BinaryChoice.middle v i) :
    (mark v (i.val - 1) : ℝ) = (BinaryChoice.bin v i).lo ∧
    (mark v i.val : ℝ) = (BinaryChoice.bin v i).hi := by
  rw [BinaryChoice.bin,ite_eq_left mid]
  exact ⟨mark_eq v _,mark_eq v _⟩

lemma x₀_eq : (x₀ v b k : ℝ) = (geo v b k).fan.a₀ := by
  cases b
  · simp only [x₀,Bool.false_eq_true,↓reduceIte,Rat.cast_neg]
    exact congrArg Neg.neg (endpoints v (yRank v false (indices v k).2) (BinaryChoice.y_mid v false _)).2
  · simp only [x₀,Seed.firstRank,↓reduceIte]
    exact (endpoints v (xRank v true (indices v k).1) (BinaryChoice.x_mid v true _)).1

lemma x₁_eq : (x₁ v b k : ℝ) = (geo v b k).fan.a := by
  cases b
  · simp only [x₁,Bool.false_eq_true,↓reduceIte,Rat.cast_neg]
    exact congrArg Neg.neg (endpoints v (yRank v false (indices v k).2) (BinaryChoice.y_mid v false _)).1
  · simp only [x₁,Seed.firstRank,↓reduceIte]
    exact (endpoints v (xRank v true (indices v k).1) (BinaryChoice.x_mid v true _)).2

lemma y₀_eq : (y₀ v b k : ℝ) = (geo v b k).fan.b := by
  cases b
  · simp only [y₀,Bool.false_eq_true,↓reduceIte,Rat.cast_neg]
    exact congrArg Neg.neg (endpoints v (xRank v false (indices v k).1) (BinaryChoice.x_mid v false _)).2
  · simp only [y₀,Seed.lastRank,↓reduceIte]
    exact (endpoints v (yRank v true (indices v k).2) (BinaryChoice.y_mid v true _)).1

lemma y₁_eq : (y₁ v b k : ℝ) = (geo v b k).fan.b₁ := by
  cases b
  · simp only [y₁,Bool.false_eq_true,↓reduceIte,Rat.cast_neg]
    exact congrArg Neg.neg (endpoints v (xRank v false (indices v k).1) (BinaryChoice.x_mid v false _)).1
  · simp only [y₁,Seed.lastRank,↓reduceIte]
    exact (endpoints v (yRank v true (indices v k).2) (BinaryChoice.y_mid v true _)).2

def move (z : Grid) : Grid := vec (z 0) (if b then z 1 else -z 1)

lemma site_move (z : Grid) :
    Survey.site (move b z) = BinaryChoice.Order.move b (Survey.site z) := by
  rw [move,site_vec]
  cases b
  · rw [ite_eq_right (by decide),Rat.cast_neg]
    rfl
  · rfl

def corners (x y : ℚ) := ends v (move b (normal x)) ∪ ends v (-move b (normal y))

lemma real_corners (x y : ℚ) : realSites (corners v b x y) =
    (geo v b k).sector x y := by
  rw [corners,real_union,ends_eq,ends_eq,site_move,site_normal,site_neg,site_move,site_normal]
  rfl

lemma real_X : realSites (corners v b (x₀ v b k) (x₁ v b k)) = (geo v b k).X := by
  rw [real_corners v b k,x₀_eq,x₁_eq]
  rfl

lemma real_Y : realSites (corners v b (y₀ v b k) (y₁ v b k)) = (geo v b k).Y := by
  rw [real_corners v b k,y₀_eq,y₁_eq]
  rfl

def base : ℚ := (v.q:ℤ)
def margin : ℚ := 1 / (v.B:ℚ)^12
def radius : ℚ := 1 / (v.B:ℚ)^10

lemma base_eq : (base v : ℝ) = (layout v).q := by
  rw [base,Rat.cast_intCast]
  rfl

lemma margin_eq : (margin v : ℝ) = (layout v).layout.χ := by
  rw [margin,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
  rfl

lemma radius_eq : (radius v : ℝ) = (layout v).box.ρ := by
  rw [radius,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
  rfl

def lowerFrac := 1 - 1/base v - 2 * margin v
def upperFrac := 1 - 1/base v + 2 * margin v

lemma lower_eq : (lowerFrac v : ℝ) = (layout v).lowerFrac := by
  simp only [lowerFrac,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,base_eq,margin_eq,OneBox.Layout.lowerFrac]

lemma upper_eq : (upperFrac v : ℝ) = (layout v).upperFrac := by
  simp only [upperFrac,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,base_eq,margin_eq,OneBox.Layout.upperFrac]

def lo := x₁ v b k + lowerFrac v * (y₀ v b k - x₁ v b k)
def hi := x₁ v b k + upperFrac v * (y₀ v b k - x₁ v b k)

lemma lo_eq : (lo v b k : ℝ) = BinaryChoice.lo (geo v b k).fan := by
  rw [lo,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,lower_eq,x₁_eq,y₀_eq]
  rfl

lemma hi_eq : (hi v b k : ℝ) = BinaryChoice.hi (geo v b k).fan := by
  rw [hi,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,upper_eq,x₁_eq,y₀_eq]
  rfl

def theta (n : ℕ) := 1 + (radius v + (n:ℚ)/degree v*(1-2*radius v))/(base v-1)

lemma theta_eq (n : ℕ) : (theta v n : ℝ) = (layout v).box.θ n := by
  simp only [theta,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_natCast,radius_eq,base_eq]
  rfl

def extra := ((upperFrac v)⁻¹ - theta v (degree v)) / degree v
def angle (n : ℕ) := theta v n + n * extra v
def gap := (1-2*radius v)/((degree v:ℚ)*(base v-1)) + extra v

lemma extra_eq : (extra v : ℝ) = RowGrid.extra (layout v) := by
  rw [extra,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_inv,upper_eq,theta_eq]
  rfl

lemma angle_eq (n : ℕ) : (angle v n : ℝ) = RowGrid.angle (layout v) n := by
  rw [angle,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,theta_eq,extra_eq]
  rfl

lemma gap_eq : (gap v : ℝ) = RowGrid.gap (layout v) := by
  simp only [gap,Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_natCast,base_eq,radius_eq,extra_eq]
  rfl

def line (n : ℕ) :=
  angle v n • ((y₀ v b k - x₁ v b k)⁻¹ • normal (x₁ v b k)) - vec 1 0

lemma site_line (n : ℕ) :
    Survey.site (line v b k n) = BinaryChoice.line (geo v b k).fan n := by
  rw [line,site_sub,site_axis,site_smul,site_smul,site_normal,angle_eq,
    Rat.cast_inv,Rat.cast_sub,y₀_eq,x₁_eq]
  rfl

def store (n : ℕ) : Finset Grid :=
  if n < degree v then {vec (-(2 * (3 / gap v))) 0} else ∅

lemma real_store (n : ℕ) : realSites (store v n) = Weight.Table.store v n := by
  unfold store Weight.Table.store
  split
  · rw [real_singleton,site_vec,Rat.cast_zero,Rat.cast_neg,Rat.cast_mul,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_ofNat,gap_eq]
    rfl
  · exact real_empty

def below (n : ℕ) := ends v (move b (line v b k n))
def above (n : ℕ) := ends v (-move b (line v b k n))

lemma real_below (n : ℕ) : realSites (below v b k n) = Weight.Half.below (geo v b k) n := by
  rw [below,ends_eq,site_move,site_line]
  rfl

lemma real_above (n : ℕ) : realSites (above v b k n) = Weight.Half.above (geo v b k) n := by
  rw [above,ends_eq,site_neg,site_move,site_line]
  rfl

def outStrength (j : ℕ) := if j = 0 then (v.B:ℚ)^5000 else (strength v:ℚ)

lemma outStrength_eq (j : ℕ) : (outStrength v j : ℝ) = OneFan.strength (layout v) j := by
  unfold outStrength OneFan.strength
  split
  · rw [Rat.cast_pow,Rat.cast_natCast]
    rfl
  · rw [Rat.cast_natCast,BinaryChoice.strength_cast]

def down (j : ℕ) (x : ℚ) := tips (outLength v j) (outStrength v j) (move b (normal x))
def up (j : ℕ) (x : ℚ) := tips (outLength v j) (outStrength v j) (-move b (normal x))

lemma real_down (j : ℕ) (x : ℚ) : realSites (down v b j x) = (geo v b k).down j x := by
  rw [down,real_tips,Rat.cast_natCast,outStrength_eq,site_move,site_normal]
  rfl

lemma real_up (j : ℕ) (x : ℚ) : realSites (up v b j x) = (geo v b k).up j x := by
  rw [up,real_tips,Rat.cast_natCast,outStrength_eq,site_neg,site_move,site_normal]
  rfl

end TicketInput.RationalView
