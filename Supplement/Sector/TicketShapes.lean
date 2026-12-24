import Supplement.Sector.TicketKeys
import Supplement.Sector.TicketRow
import Supplement.Sector.ExactAmounts

/-! The tap and row have intercepts -front and back. Their difference
vanishes at ξ. In an input row the two endpoints can be different. -/
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Primes
open UniformDigits UniformDigits.Whole.End UniformDigits.BinaryCompute UniformDigits.BinomialRead

namespace TicketAmounts

structure Shape where
  tap : ℚ
  row : ℚ
  front : ℚ
  back : ℚ

def Shape.span (s : Shape) : ℚ := s.tap - s.row
def Shape.ξ (s : Shape) : ℚ := (s.front+s.back)/s.span

def shapeAt (speed h l R : ℚ) : Shape :=
  ⟨speed+h, speed-h, h*l, h*R⟩

def highShape (H : ℕ) : Shape :=
  let c := (1/(2:ℚ)^H)/64
  ⟨1/4,0,c,c⟩

variable (v : Params) (n : ℕ) (T : Restart.Table)

def top (i : BinaryAngles.Idx v n) (z : ↥(cells v n T i)) : ℚ :=
  (2:ℚ)^((atPosition v i.1).e-1)*z.val.2

def lowShape (i : BinaryAngles.Idx v n) (z : ↥(cells v n T i)) (j : ℕ) : Shape :=
  shapeAt (32*v.m) ((v.m:ℚ)^10) (2^j*z.val.1) (top v n T i z)

def shape (H w : ℕ) : Axis v n T w → Shape
  | ⟨.inl ⟨i,d⟩,z⟩ => lowShape v n T i z d.val
  | ⟨.inr _,_⟩ => highShape H

noncomputable section
variable {outer core : Band} (reg : RegularL v.b v.m v.q outer core)
    (ht : Restart.Prints T outer) (H w : ℕ)

lemma top_eq (i : BinaryAngles.Idx v n) (z : ↥(cells v n T i)) :
    (top v n T i z:ℝ) = (Single.plan v n reg i).R (cellEquiv v n T reg ht i z) := by
  unfold top
  push_cast
  rfl

structure Match (s : Shape) (r h : Pair) : Prop where
  tap : h.site = (s.tap:ℝ) • axis
  row : r.site = (s.row:ℝ) • axis
  front : h.b = -(s.front:ℝ)
  back : r.b = (s.back:ℝ)
  positive : 0 < s.span
  offset : 0 < s.front + s.back

lemma matches_shape (d : Axis v n T w) :
    Match (shape v n T H w d)
      (Rows.row (Single.plan v n reg) n w H (rowEquiv v n T reg ht w d))
      (Rows.loc (Single.plan v n reg) n w H (rowEquiv v n T reg ht w d)) := by
  rcases d with ⟨⟨i,j⟩|⟨i,j⟩,z⟩
  · change ↥(cells v n T i) at z
    rw [rowEquiv_left v n T reg ht w i j z]
    let a := Single.plan v n reg i
    have hl : 0 < z.val.1 := by
      exact_mod_cast (show 0 < (z.val.1:ℝ) from a.left (cellEquiv v n T reg ht i z))
    have hr : 0 < top v n T i z := by
      have h := a.right (cellEquiv v n T reg ht i z)
      rw [← top_eq] at h
      exact_mod_cast h
    have hm := v.m_pos
    simp only [shape,lowShape,shapeAt,Rows.loc,Rows.row]
    constructor
    · push_cast; rfl
    · push_cast; rfl
    · push_cast; rfl
    · rw [Rat.cast_mul,top_eq v n T reg ht]; push_cast; rfl
    · change 0 < 32 * (v.m:ℚ) + (v.m:ℚ)^10 - (32*v.m-(v.m:ℚ)^10)
      linarith only [show 0 < (v.m:ℚ)^10 by positivity]
    · dsimp only
      positivity
  · change Unit at z
    rw [rowEquiv_right v n T reg ht w i j z]
    simp only [shape,highShape,Rows.row,Rows.loc]
    constructor
    · push_cast; rfl
    · simp [outputMask]
    · simp [outputMask,RampBand.seed,Disk.Binary.Sensor.σ]
    · simp [outputMask,RampBand.seed,Disk.Binary.Sensor.σ]
    · norm_num [Shape.span]
    · dsimp only
      positivity

lemma Match.pos {s : Shape} {r h : Pair} (m : Match s r h) : 0 < s.ξ :=
  div_pos m.offset m.positive

end
end TicketAmounts
