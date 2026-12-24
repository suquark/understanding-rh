import RH.Digits.Holdings.WeightHolds
import RH.Digits.Rows.WeightProgram
import RH.Digits.Parameters.WeightParams
import RH.Digits.Multiplicity.WeightTag

/-! The paid row is a scalar. Every nonconstant multiplier is a single
local function of the first bit and its label. It needs no extra cut. -/
namespace UniformDigits.Weight.Paid
open OneFan (Point)
open OneHold (Plane Seed)
open OneLine (Scale)
open OneCompute (Input)
open BinomialRow (mix)
open OnePolynomial (r)
variable {I K Ω R : Type*} [CommRing R]
variable {v : Program.Params} {H : PositiveRead.Rules K I (v.q : ℤ)}
  {g : Plane H} {d : TagStep.Rules R Point Ω v.m} {φ : (I → ℤ) →+* R}
  {w : I → Input} {t : I → OneCompute.Fan}
  {lo hi : R}

private theorem map_factor {F : Type*} [CommRing F] (ψ : R →+* F) (m h : ℕ) (x : R) (n : ℕ) :
    ψ (factor m h x n) = factor m h (ψ x) n := by
  unfold factor
  split <;> simp

private theorem map_core {F : Type*} [CommRing F] (ψ : R →+* F) (m h : ℕ)
    (Γ x A : R) (S C : ℕ → R) :
    ψ (core m h Γ x A S C) = core m h (ψ Γ) (ψ x) (ψ A)
      (fun n => ψ (S n)) (fun n => ψ (C n)) := by
  simp only [core,BinomialRow.part,map_sum,map_mul,map_pow,map_add,map_intCast,
    map_natCast,map_factor]

section
variable (v w)

private def first (n : ℕ) (i : I) := Program.S v (w i) n
private def second (n : ℕ) (i : I) := Program.C v (w i) n

private theorem signal_eq (φ : (I → ℤ) →+* R) :
    φ (OneCompute.signal v w) =
      (Program.gamma v : R) * φ (fun i => (w i).x) + φ (fun i => ((w i).A : ℤ)) := by
  rw [← map_intCast φ, ← map_mul, ← map_add, Program.gamma_eq]
  rfl

private theorem mixed (φ : (I → ℤ) →+* R) (n : ℕ) :
    mix ((Program.gamma v : R) * φ (fun i => (w i).x) + φ (fun i => ((w i).A : ℤ)))
      (fun j => φ (second v w j)) n = φ (first v w n) := by
  rw [← signal_eq, ← BinomialRow.map_mix]
  have eq : second v w = mix (-(OneCompute.signal v w)) (first v w) := by
    funext j i
    rw [BinomialRow.eval_mix]
    simp only [second, Program.C_eq, first, Program.L, OneCompute.signal,Pi.neg_apply,
      Program.gamma_eq]
  rw [eq,BinomialRow.mix_mix,add_neg_cancel,BinomialRow.mix_id]

private theorem gain_eq (φ : (I → ℤ) →+* R) :
    φ (fun i => Program.gain v (w i)) =
      core v.m v.h (Program.gamma v : R) (φ (fun i => (w i).x))
        (φ (fun i => ((w i).A : ℤ))) (fun n => φ (first v w n)) (fun n => φ (second v w n)) := by
  rw [← map_intCast φ, ← map_core]
  apply congrArg φ
  funext i
  exact (Program.gain_eq v (w i)).trans
    (map_core (Pi.evalRingHom (fun _ : I => ℤ) i) v.m v.h
      (Program.gamma v : I → ℤ) (fun j => (w j).x)
      (fun j => ((w j).A : ℤ)) (first v w) (second v w)).symm

end

def Coefficients (u : Holds v g w t) : Prop :=
  ∀ n k : ℕ, g.held u.Ux (fun i => factor v.m v.h (w i).x n * ((w i).A : ℤ)^k)

theorem on_target (u : Holds v g w t) (coeff : Coefficients u) (seed : Seed g d φ)
    (cut : OneFan.Horizontal (D := (Scale.ofInput v).D) d
      (φ (OneCompute.signal v w)) lo hi)
    (one : d.F (φ (OneCompute.signal v w)) 1
      (fun _ p => ¬ (Scale.ofInput v).D.box.Band p)) :
    d.F (φ (fun i => Program.gain v (w i))) v.m
      (fun _ p => ¬ RowGrid.selected (Scale.ofInput v).D (u.fan.coord p)) := by
  rw [signal_eq] at cut one
  rw [gain_eq]
  have hp := (Scale.ofInput v).D.layout.Z_pos
  refine Fan.Table.on_target (a := u.fan) (D := (Scale.ofInput v).D) (Γ := Program.gamma v)
    (y := φ (fun i => (w i).y)) (lo := lo) (hi := hi) ?_ v.h_dvd rfl
  refine ⟨?_,?_,fun n _ => mixed v w φ n,?_,?_,seed.outside hp u.left u.xoff,
    seed.outside hp u.right u.yoff,seed.outside hp u.label u.xoff,?_,cut,one⟩
  · apply congrArg φ
    funext i
    simp only [second,Program.C_eq,BinomialRow.mix_zero,Program.S_zero]
  · rw [show first v w (Scale.ofInput v).D.r = 0 from
      funext (fun i => Program.S_end v (w i)),map_zero]
  · intro n hn hr
    have paid := seed.outside hp (u.high n hn hr.le) (u.above n hn hr.le)
    have e : (fun i => (Program.split v (w i) n).2) = -second v w n :=
      funext fun i => congrArg Prod.snd (Program.split_eq v (w i) n hn hr)
    rw [e,map_neg] at paid
    exact paid
  · intro n hn hr
    have paid := seed.outside hp (u.low n hn hr.le) (u.below n hn hr.le)
    have e : (fun i => (Program.split v (w i) n).1) = first v w n :=
      funext fun i => congrArg Prod.fst (Program.split_eq v (w i) n hn hr)
    rw [e] at paid
    exact paid
  · intro n k
    rw [← map_pow, ← map_factor, ← map_mul]
    have e : factor v.m v.h (fun i => (w i).x) n * (fun i => ((w i).A : ℤ))^k =
        (fun i => factor v.m v.h (w i).x n * ((w i).A : ℤ)^k) := by
      funext i
      rw [Pi.mul_apply,Pi.pow_apply]
      exact congrArg (· * ((w i).A : ℤ)^k)
        (map_factor (Pi.evalRingHom (fun _ : I => ℤ) i) v.m v.h (fun i => (w i).x) n)
    have paid := seed.outside hp (coeff n k) u.xoff
    rw [← e] at paid
    exact paid

end UniformDigits.Weight.Paid
