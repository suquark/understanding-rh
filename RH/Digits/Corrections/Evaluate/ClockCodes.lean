module
public import RH.Digits.Corrections.Evaluate.ClockFan
public import RH.Digits.Recovery.Geometry.ExactCorner
public import RH.Digits.Corrections.Geometry.Grid
public import RH.Digits.Recovery.Signals.CircuitGates

/-! A clock pitch needs only four rational slopes. All pitches at one
scale have the same nominal bin times. The two endpoint cuts, normals,
and selected outputs depend on the four slopes. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan ExactSites Geometry
open OAI.NumberTheory.Transcendence.Tensor (Plane)

structure Angles where
  x : ℚ
  y : ℚ
  lo : ℚ
  hi : ℚ

def first (q : ℕ) : ℚ := 1 - 1/q
def step (q k : ℕ) : ℚ := 1/(10*q*k)/100

def tick (q k : ℕ) : Bin (4000*k) → ℚ
  | .back | .low => first q
  | .mid i => first q + ((i.val-2:ℕ):ℚ) * step q k
  | .high => 1+3*(1/(q:ℚ))

namespace Angles
variable (a : Angles)

def nrm : Coord := (a.y-a.x)⁻¹ • (![0,1] - a.x • (![1,0] : Coord))
def opening := ((a.hi-a.x)/(a.y-a.x))⁻¹
def closing := ((a.lo-a.x)/(a.y-a.x))⁻¹
def indices (q k : ℕ) :=
  Geometry.pair ((a.opening-first q)/step q k) ((a.closing-first q)/step q k)

def cut (q k i : ℕ) : ℚ :=
  let u := a.indices q k
  match edge u.1 u.2 i with
  | .opening => a.opening
  | .closing => a.closing
  | .mesh => first q + i * step q k

def dirs (q k : ℕ) : Route.Directions (4000*k) :=
  ⟨a.nrm,fun i => ![1,0] - (a.cut q k i) • a.nrm⟩

def ends (q k : ℕ) : Finset (Bin (4000*k)) :=
  let u := a.indices q k
  (ExactSites.bins (4000*k)).all.toFinset.filter (fun i => Geometry.output u.1 u.2 i)

variable {p : Params} {c : Frame p}

structure Exact (a : Angles) (c : Frame p) : Prop where
  x : (a.x:ℝ) = c.Ix.hi
  y : (a.y:ℝ) = c.Iy.lo
  lo : (a.lo:ℝ) = c.Iw.lo
  hi : (a.hi:ℝ) = c.Iw.hi

variable {a}
lemma axis_ok : point ![1,0] = axis := by simp [axis]

lemma nrm_ok (h : Exact a c) : point a.nrm = c.normal := by
  have up : point ![0,1] = (EuclideanSpace.single 1 (1:ℝ) : Plane) := by
    ext i; fin_cases i <;> simp [point,EuclideanSpace.single]
  rw [nrm,point_smul,point_sub,point_smul,up,axis_ok]
  simp [h.x,h.y,Frame.normal,Frame.gap]

lemma opening_ok (h : Exact a c) : (a.opening:ℝ) = c.openTime := by
  simp [opening,h.x,h.y,h.hi,Frame.openTime,Frame.ratio,Frame.gap]
lemma closing_ok (h : Exact a c) : (a.closing:ℝ) = c.closeTime := by
  simp [closing,h.x,h.y,h.lo,Frame.closeTime,Frame.ratio,Frame.gap]

lemma first_ok (p : Params) : (first p.q:ℝ) = L p := by simp [first,L,ρ]
lemma step_ok (p : Params) : (step p.q p.k:ℝ) = δ p := by simp [step,δ,Params.a]

lemma location (h : Exact a c) :
    Located c (a.indices p.q p.k).1 (a.indices p.q p.k).2 := by
  have one (z : ℚ) :
      |(((z-first p.q)/step p.q p.k:ℚ):ℝ)*δ p - ((z:ℝ)-L p)| ≤ δ p/2 := by
    have pos : 0 < δ p := by linarith [rates p]
    rw [Rat.cast_div,Rat.cast_sub,first_ok,step_ok,div_mul_cancel₀ _ pos.ne',sub_self,abs_zero]
    positivity
  have left := one a.opening
  have right := one a.closing
  rw [opening_ok h] at left
  rw [closing_ok h] at right
  exact locate c left right

end Angles
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
