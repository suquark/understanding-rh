module
public import RH.Coefficients.FiniteCuts.Tables.EarlyRules
/-! Actual early pulse. The row list is finite and chosen prior to
the centre, the place and the receiving system. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Early
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Primes NumberField Filter
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Activation Activation.LowSensors Planar Resonance Resonance.Propagate Tables
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {p : Params q}
    {E : Type} {n : ℕ} {V : View Plane E}
    {S : Sensors (𝓞 K) E} {v : FinPlace K} {ρ ℓ : ℝ}
    {rows : RowSet E (𝓞 K)} {s : Setup p V n (𝓞 K × 𝓞 K)}
    {w : Window p}

variable [Fintype E] [Encodable E] {o : Sig n E (𝓞 K × 𝓞 K)}

theorem propagate (pulse : Pulse s o) (j : Fin n) :
    good (sharpWindow p) s p.k (o j) ((sharpWindow p).band p.k (3*p.k)) := by
  let f := propagation (sharpWindow p) s
  refine f.propagate_thin pulse.derived le_rfl ?_ j
  intro k
  change good (sharpWindow p) s 1 (s.Y k) _
  refine .of_forall fun L S v x ρ pre => ?_
  exact (pre k).mono (compl_subset_compl.mpr inter_subset_left)

variable {Q : DigitPrime K} {sa : ScaleParams} {sc : Scale Q.q sa}
    {params : Params Q.q} {setup : Setup params V n (𝓞 K × 𝓞 K)}

/-- The hypotheses on each low are the band and speed bounds in the
existing pulse construction. -/
structure Input (setup : Setup params V n (𝓞 K × 𝓞 K))
    (sc : Scale Q.q sa) where
  degree : params.k = sc.m
  depth_bound : 3 * (sc.m : ℝ)^103 ≤ params.B^8
  lows : Fin n → Low Q E
  signal : ∀ i, (lows i).x = full setup.Y i
  speed : ∀ i, (params.k:ℝ) ≤ (lows i).v
  band : ∀ i (r : ℝ), r * params.k ∈ sc.L.carrier → r ∈ (lows i).S.carrier

theorem Input.ready_at (h : Input setup sc)
    (depth : ∀ i, ∃ C, 1 ≤ C ∧ Depth S (h.lows i) ρ C) (mem : ℓ ∈ sc.core.carrier) :
    ready (sharpWindow params) setup S rows v ℓ ρ := by
  intro i
  obtain ⟨C,hC,d⟩ := depth i
  have a := at_sensor (rows:=rows) (v:=v) (m:=params.k) d hC (sc.core.pos_of_mem mem)
  rw [h.signal i] at a
  have ok := ((job (entries S rows v params.k) ℓ ρ).exchange readAt.dummy params.k_pos).mp a
  refine ok.mono ?_
  intro z hz hb
  apply hz
  have hh : z 0 ∈ (sharpWindow params).trims 0 := by
    simpa only [Window.band,mem_ofPred_eq,Nat.cast_one,div_one] using hb
  have l := (near_unit params hh).1
  have pos := pos_of_mul_pos_right (by linarith : 0 < (params.k:ℝ)*z 0) (by positivity)
  exact ⟨h.band i _ (tag_inside params sc h.degree h.depth_bound mem hh),
    l.trans_le (mul_le_mul_of_nonneg_right (h.speed i) pos.le)⟩

theorem early_local (pulse : Pulse setup o) (factor : 𝓞 K) :
    ∀ᶠ L in rowLists V (𝓞 K),
      ∀ (S : Sensors (𝓞 K) E) (v : FinPlace K) (ρ : ℝ),
      ∀ h : Input setup sc, (∀ i, ∃ C, 1 ≤ C ∧ Depth S (h.lows i) ρ C) → ∀ j,
        Local (entries S L v sc.m) sc.core ρ sc.m (v.toWhole ∘ (factor • full o j)) := by
  have all := eventually_all.mpr (propagate pulse)
  filter_upwards [all] with L rule S v ρ a deep j ℓ mem
  have source := rule j S v ℓ ρ (a.ready_at (v:=v) deep mem)
  have x : readAt S L v ℓ ρ params.k params.k (full o j) targetᶜ := by
    apply readAt.launch.mpr
    refine source.mono (compl_subset_compl.mpr ?_)
    intro z hz
    change z 0 / (params.k:ℝ) ∈ (sharpWindow params).trims (3*params.k)
    rw [hz.1,sharp_output]
    exact Set.mem_singleton _
  change readAt S L v ℓ ρ sc.m sc.m (factor • full o j) targetᶜ
  rw [← a.degree]
  exact x.smul _

theorem early_plan (pulse : Pulse setup o) (factor : 𝓞 K) (h : Input setup sc)
    (depth : ∀ i, ∃ C, 1 ≤ C ∧ Depth S (h.lows i) ρ C)
    (hρ : 0 < ρ) (v : FinPlace K) :
    Plan V S v.toWhole v.resPrime.val sc.m
      (Plan.narrow (strip (Q:=Q) sc v (ρ/2))) Plan.aim
      (fun j => v.toWhole ∘ (factor • full o j)) := by
  obtain ⟨L,valid,available⟩ := ((listValid V (𝓞 K)).and
    (early_local (sc:=sc) pulse factor)).exists
  exact inside_grid_finite (ys:=fun j => factor • full o j) hρ
    (fun z hz => valid z.1 z.2 hz) (available S v ρ h depth)


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Early
end
