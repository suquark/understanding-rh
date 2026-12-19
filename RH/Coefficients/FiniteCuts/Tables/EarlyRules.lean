module
public import RH.Coefficients.FiniteCuts.Tables.AtPrime
public import RH.Digits.Recovery.Depth.Engine
public import RH.Digits.Recovery.Circuits.Derived
public import RH.Digits.Recovery.Depth.LowBand

/-! Use the two finite coordinates throughout the early-digit computation.
An eventual property of rowLists is a condition on a finite union of lists. -/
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

/-- Each circuit label is a pair. The second coordinate supplies the full signal. -/
def project (v : FinPlace K) (E : Type) :
    (E → 𝓞 K × 𝓞 K) →+* Form v.whole E :=
  (readAt.cast v E).comp ((RingHom.snd (𝓞 K) (𝓞 K)).compLeft E)

def test (S : Sensors (𝓞 K) E) (rows : RowSet E (𝓞 K))
    (v : FinPlace K) (ℓ ρ : ℝ) (m : ℕ) :=
  readAt.output S rows v ℓ ρ m

variable [Fintype E] [Encodable E]

def ready (w : Window p) (s : Setup p V n (𝓞 K × 𝓞 K)) (S : Sensors (𝓞 K) E)
    (rows : RowSet E (𝓞 K)) (v : FinPlace K) (ℓ ρ : ℝ) :=
  ∀ j, inside (test S rows v ℓ ρ p.k) 1 (project v E (s.Y j)) (w.band 1 0)ᶜ

def good (w : Window p) (s : Setup p V n (𝓞 K × 𝓞 K))
    (i : ℕ) (x : E → 𝓞 K × 𝓞 K) (U : Set Plane) :=
  ∀ᶠ L in rowLists V (𝓞 K), ∀ (S : Sensors (𝓞 K) E) (v : FinPlace K) (ℓ ρ : ℝ),
    ready w s S L v ℓ ρ →
      inside (test S L v ℓ ρ p.k) i (project v E x) Uᶜ

omit [NumberField K] [Fintype E] [Encodable E] in
lemma walls {U : Cell} {x : E → 𝓞 K × 𝓞 K} (h : V.center.HoldsOn U x) :
    ∀ᶠ L in rowLists V (𝓞 K), Listed L U (Prod.snd ∘ x) :=
  listCell _ _ (fun u hu => (h u hu).map Prod.snd)

lemma thin_entry {U : Cell} {x : E → 𝓞 K × 𝓞 K}
    (listed : Listed rows U (Prod.snd ∘ x)) :
    inside (test S rows v ℓ ρ p.k) p.k (project v E x) (thin p U) := by
  have h : readAt S rows v ℓ ρ p.k p.k (Prod.snd ∘ x) {z | U.support z ≤ 3/4} :=
    at_cell listed
  refine (readAt.launch.mp h).mono ?_
  exact fun _ hp => le_trans hp (by norm_num : (3:ℝ)/4 ≤ 1)

def propagation (w : Window p) (s : Setup p V n (𝓞 K × 𝓞 K)) :
    Propagator w V (𝓞 K × 𝓞 K) where
  Good := good w s
  subset h sub := by
    filter_upwards [h] with L hl S v ℓ ρ start
    exact (hl S v ℓ ρ start).mono (compl_subset_compl.mpr sub)
  union h k := by
    filter_upwards [h,k] with L hl kl S v ℓ ρ start
    rw [compl_union]
    exact (hl S v ℓ ρ start).meet (kl S v ℓ ρ start)
  zero := by
    intro i U
    refine .of_forall fun L S v ℓ ρ _ => ?_
    rw [map_zero]
    exact inside.zero _ _ _
  sub h k := by
    filter_upwards [h,k] with L hl kl S v ℓ ρ start
    rw [map_sub]
    have neg := (kl S v ℓ ρ start).smul (-1)
    rw [neg_one_smul] at neg
    rw [sub_eq_add_neg]
    exact ((hl S v ℓ ρ start).add neg).mono (union_subset le_rfl le_rfl)
  wall hx _ := by
    filter_upwards [walls hx] with L l S v ℓ ρ _
    refine ((thin_entry (p:=p) (S:=S) (v:=v) (ℓ:=ℓ) (ρ:=ρ) l).top _).mono ?_
    exact fun _ h k => k.2 h
  mul {_ _ _ _ _ i _} ha hb _ _ hx hy _ _ hgeom := by
    filter_upwards [hx,hy,walls ha,walls hb] with L x y a b S v ℓ ρ start
    rw [map_mul, Nat.add_comm i]
    have ax := thin_entry (p:=p) (S:=S) (v:=v) (ℓ:=ℓ) (ρ:=ρ) a
    have by' := thin_entry (p:=p) (S:=S) (v:=v) (ℓ:=ℓ) (ρ:=ρ) b
    refine (ax.product by' (x S v ℓ ρ start) (y S v ℓ ρ start)).mono ?_
    rintro _ ⟨u,z,rfl,hu,hz,bad⟩ dest
    rw [Nat.add_comm 1 i] at dest
    obtain ⟨f,g⟩ := hgeom u z dest hu hz
    rcases bad with h|h|⟨h,_⟩
    · exact h f
    · exact h g
    · subst u
      have q := w.eta_le (show 0 < 1 by decide) f
      exact p.eta_pos.not_ge q
  bit hz hw _ hx hi _ := by
    filter_upwards [hx,walls hz] with L x a S v ℓ ρ start
    rw [map_mul]
    have az := thin_entry (p:=p) (S:=S) (v:=v) (ℓ:=ℓ) (ρ:=ρ) a
    refine (az.carry (x S v ℓ ρ start)).mono ?_
    rintro _ ⟨u,z,rfl,hu,hz,_⟩ dest
    exact hz (hw.step hi dest hu)


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts.Early
end
