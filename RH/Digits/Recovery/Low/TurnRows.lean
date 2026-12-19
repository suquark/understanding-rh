module
public import RH.Digits.Recovery.Low.TurnLow
public import RH.Digits.Recovery.Low.TurnListed
public import RH.Digits.Recovery.Circuits.Digits

/-! One low digit is specified by the list of initial pairs and the step
multiplier. The output includes the actual integer signals read by later
digits. The equivalence of labels only occurs in the correctness proof. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.NumericPulse
open Fan.PulseCode Resonance DigitLabels Primes NumberField

def calculate (q b m n k : ℕ) [NeZero q] (factor : ℤ)
    (a : Resonance.Labels q n → Start n Pairs) :
    RowJob (plan b m n k (Initial.rows q n b) a).E (Fin n) n :=
  let y := plan b m n k (Initial.rows q n b) a
  { data := y.data
    order := DigitOrder.fin n
    points _ := ExactSites.kin b
    speed _ := 10 * k
    rule _ := .scale k
    signal i e := ((a (y.old e)).2 i).2
    add i e := factor * whole b k (Initial.index ∘ y.old) (columns y.value) i e }

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {n b : ℕ} {Q : DigitPrime K} {p : Params Q.q} {sa : ScaleParams}
  {s : Scale Q.q sa} {d : Digit s} {r : Realization Q p n}

noncomputable def seed (Q : DigitPrime K) (n : ℕ) (e : Resonance.Labels Q.q n) :
    Start n Pairs := (Initial.ctrl e,fun i => chart K (Initial.input Q i e))

structure Printed (d : Digit s) (r : Realization Q p n)
    (job : RowJob r.T.E (Fin n) n) : Prop where
  view : Shows job.data.cols r.T.view
  hull : ∀ i, (r.lows s i).cell = Cell.hull ((job.points i).image ExactSites.point)
  height : ∀ i, (job.speed i : ℝ) = (r.lows s i).v
  digits : ∀ D : Finset (ℚ × ℚ), s.L.intervals = D.image (fun t => ((t.1:ℝ),(t.2:ℝ))) →
    ∀ i, (r.lows s i).S.intervals =
      (LowRule.read D (job.rule i)).image (fun t => ((t.1:ℝ),(t.2:ℝ)))
  signal : ∀ i e, job.signal i e = chartIntegral K ((r.lows s i).x e)
  add : ∀ i e, job.add i e = chartIntegral K (r.z d i e)

def Printed.lows {job : RowJob r.T.E (Fin n) n} (h : Printed d r job) :
    LowPoints s.L (r.lows s) :=
  ⟨job.order,job.points,job.speed,h.hull,h.height,job.rule,h.digits⟩

theorem issued (t : Tuned Q p d) (eb : (b:ℚ) = d.sizeQ)
    (program : coded b r) :
    ∃ u : r.T.E ≃ (plan b p.count n p.k (Initial.rows Q.q n b) (seed Q n)).E,
      Printed d r ((calculate Q.q b p.count n p.k
        (chartIntegral K (Q.step (d.j-p.k))) (seed Q n)).pull u) := by
  have eB : (b:ℝ) = p.B := (Rat.cast_natCast b).symm.trans
    ((congrArg Rat.cast eb).trans (d.cast_size.trans t.B.symm))
  let y := plan b p.count n p.k (Initial.rows Q.q n b) (seed Q n)
  obtain ⟨u,view,m,v⟩ := program.run eB (seed Q n) (fun _ => rfl)
  have old : y.old ∘ u = r.f.proj := funext m
  have same : y.value ∘ u = report r.fork := funext v
  refine ⟨u,view,?_,?_,?_,?_,?_⟩
  · intro i
    change _ = Cell.hull ((ExactSites.kin b).image _)
    rw [eb,ExactSites.kin_spec (d.cast_size.trans t.B.symm)]
    rfl
  · intro i
    change ((10 * (p.k:ℚ) : ℚ):ℝ) = 10 * p.k
    push_cast
    rfl
  · intro D hD _
    change (s.L.div (by exact_mod_cast p.k_pos : 0 < (p.k:ℝ))).intervals =
      (LowRule.read D (.scale p.k)).image _
    simp only [LowRule.read,Primes.Band.div,hD,Finset.image_image,Function.comp_def,
      Rat.cast_div,Rat.cast_natCast]
  · intro i e
    change ((seed Q n ((y.old ∘ u) e)).2 i).2 = _
    rw [old]
    rfl
  · intro i e
    change chartIntegral K (Q.step (d.j-p.k)) *
      whole b p.k (Initial.index ∘ (y.old ∘ u)) (columns (y.value ∘ u)) i e = _
    have ctrl : Initial.index ∘ r.f.proj = r.setup.ctrl := r.ctrl.symm
    rw [old,same,ctrl,Realization.z,map_mul]
    exact congrArg (_ * ·) (whole_ok eB ((chartIntegral K).toRingHom.comp (RingHom.snd _ _))
      r.fork r.setup.ctrl (columns (report r.fork)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) i e)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.NumericPulse
end
