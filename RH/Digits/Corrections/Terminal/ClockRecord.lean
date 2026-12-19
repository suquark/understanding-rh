module
public import RH.Digits.Corrections.Terminal.ClockAmount

/-! The relabelled row carries both the low signals and their actual
integer sum. The whole packet correction is subtracted before the
next digit is read. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa} {C : ℕ}
  (b : Upgrade.Batch Q s C n) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n b.p.B)
  {u : b.base.E ≃ E} {ix : X ≃ b.bank.X} {iw : W ≃ b.bank.W}
  {iy : d.Y ≃ b.bits.Bit} {v : b.bits.Fresh ≃ d.Fresh}
  (packet : a.Links b.bank u ix iw) (bit : d.Links b.bits u ix iy v)

variable {U : ℕ} (hU : widthCoordCost K ≤ U)
  (field : (Fan.fieldCut K U : ℝ) ≤ Realization.Q b.p)
  (e : Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e)
  (g : Data E) (hg : Displays g u b.base.view)
  (gamma : chartIntegral K (Q.β b.p.r) = (Q.q:ℤ)^b.p.r)

open Upgrade.Batch DigitSum
variable {T : State} (t : Digit s) (ht : ¬ t.low) (f : Hom b.start T)
    (z : T.E → b.Entry → 𝓞 K) (factor : chartIntegral K (Q.step t.j) = (Q.q:ℤ)^t.j)
    {size : ℕ} (num : (size:ℚ) = t.sizeQ) (scale : b.bank.M = t.R^210)

structure Written {F I : Type} (L : Band) (V : View Plane F)
    (a : I → Low Q F) (val : Fin n → F → 𝓞 K) (j : RowJob F I n) : Prop where
  listed : Shows j.data.cols V
  hull : ∀ i, (a i).cell = Cell.hull ((j.points i).image ExactSites.point)
  height : ∀ i, (j.speed i : ℝ) = (a i).v
  digits : ∀ D : IntervalTable, L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    ∀ i, (a i).S.intervals = (LowRule.read D (j.rule i)).image (fun p => ((p.1:ℝ),(p.2:ℝ)))
  low : ∀ i e, j.signal i e = chartIntegral K ((a i).x e)
  high : ∀ i e, j.add i e = chartIntegral K (val i e)

include packet bit gamma factor ht num scale in
theorem record (out : (table Q.q b.p.r a d e g).Matches ((u.prodCongr v) ∘ f) T.view
        (fun x i => chartIntegral K (z x (positions b d iw iy i)))) :
    let j := job Q.q s.m size t.j b.p.r b.p.d a d e g
    ∃ w : T.E ≃ (table Q.q b.p.r a d e g).E, Written s.L T.view
      ((b.lows f) ∘ indices b d ix iy) (b.signal t f (combined b t z)) (j.pull w) := by
  intro j
  obtain ⟨w,seen,old,val⟩ := out
  refine ⟨w,seen,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,l,y,i⟩
    change (b.lows f (ix x,l,iy y,i)).cell = Cell.hull ((a.xGrid x).image ExactSites.point)
    rw [packet.grid_eq,b.valid.x_exact]
    exact b.bits.low_cell _
  · intro l
    rw [Function.comp_apply,lows,Low.v_comap,b.bits.low_v]
    change ((((s.m:ℚ)*(size:ℚ)^210)^40:ℚ):ℝ) = ((s.m:ℝ)*b.bank.M)^40
    rw [num]
    push_cast
    rw [scale,t.cast_size]
  · rintro _ _ ⟨x,l,y,i⟩
    change (b.lows f (ix x,l,iy y,i)).S.intervals =
      (d.intervals (x,l,y,i)).image _
    rw [bit.bands]
    exact b.bits.band_eq _
  · rintro ⟨x,l,y,i⟩ r
    let o := table Q.q b.p.r a d e g
    change (Q.q:ℤ)^b.p.r * d.bit x l y (o.old (w r)) + d.pad (x,l,y,i) (o.old (w r)) =
      chartIntegral K ((b.bits.low (ix x,l,iy y,i)).x (f r))
    have prev : o.old (w r) = (u.prodCongr v) (f r) := old r
    rw [prev,b.bits.low_x,map_add,map_mul,gamma,bit.bit_eq,bit.pad_eq]
  · intro l r
    let o := table Q.q b.p.r a d e g
    change amount Q.q t.j b.p.r b.p.d a d l (o.old (w r)).1 (o.value (w r)) = _
    have prev : o.old (w r) = (u.prodCongr v) (f r) := old r
    have value : o.value (w r) = fun i => chartIntegral K (z r (positions b d iw iy i)) := val r
    rw [prev,value]
    exact amount_ok b a d packet bit gamma t ht f z factor l r

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
