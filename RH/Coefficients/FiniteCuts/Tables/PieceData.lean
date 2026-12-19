module
public import RH.Coefficients.FiniteCuts.Tables.Ingredients
public import RH.Digits.Recovery.Circuits.Sig

/-! Linear combinations of clock outputs in one lane, then a permutation.
The calculation reuses the integer coefficient identity of the digit proof. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose Primes NumberField
open OAI.NumberTheory.Transcendence.Arith (FinPlace)
open Activation Activation.LowSensors Planar Clock Clock.Geometry Clock.Arithmetic

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
    {E : Type} {S : Sensors (𝓞 K) E} {v : FinPlace K}
    {ρ ℓ : ℝ} {rows : RowSet E (𝓞 K)} {p : Params}
    {γ : 𝓞 K} {m n : ℕ} {τ : Type} {a : τ → Low Q E}

open Resonance


/-- The data for one corrected term in the late digit construction. -/
structure PieceData (Q : DigitPrime K) (p : Params) (lows : τ → Low Q E)
    (rows : RowSet E (𝓞 K)) (B : Band) (ι : Type) [Fintype ι] where
  w : E → 𝓞 K
  a : 𝓞 K
  u : 𝓞 K
  scaling : u * Q.β p.r ^ p.d = a
  result : Set Plane
  c : ι → 𝓞 K
  J : ι → Job p (Q.β p.r) E
  same : ∀ i, (J i).Iw.interior = fun z => z ∈ result
  r : ι → E → 𝓞 K
  data : ∀ i, Nonempty (Recorded (J i) (r i) Q lows rows B)
  agree : FromRows rows (w - ∑ i, c i • ((J i).bit * (J i).y)) (horizon ∩ result)ᶜ
  vanish : FromRows rows w (horizon ∩ resultᶜ)ᶜ

variable {ι : Type} [Fintype ι] {B : Band}

namespace PieceData
variable (b : PieceData Q p a rows B ι)

def value : E → 𝓞 K := b.a • b.w - b.u • (∑ i, b.c i • b.r i)

lemma identity : b.value =
    b.a • (b.w - ∑ i, b.c i • ((b.J i).bit * (b.J i).y)) +
      b.u • (∑ i, b.c i • (Q.β p.r ^ p.d • ((b.J i).bit * (b.J i).y) - b.r i)) := by
  let f := fun i => b.c i • ((b.J i).bit * (b.J i).y)
  have each (i : ι) : b.c i • (Q.β p.r ^ p.d • ((b.J i).bit * (b.J i).y) - b.r i) =
      Q.β p.r ^ p.d • f i - b.c i • b.r i := by
    rw [smul_sub,smul_comm]
  simp_rw [each]
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,smul_sub,smul_sub,smul_smul b.u,b.scaling]
  unfold value f
  abel

variable [Fintype E] [Encodable E]

theorem on_strip (depth : ∀ i, ∃ C, 1 ≤ C ∧ Depth S (a i) ρ C)
    (small : Q.q < v.resPrime.val) (mem : ℓ ∈ B.carrier) :
    readAt S rows v ℓ ρ p.m p.m b.value horizonᶜ := by
  have pass (i) :
      readAt S rows v ℓ ρ p.m p.m
        (Q.β p.r ^ p.d • ((b.J i).bit * (b.J i).y) - b.r i) (ending (b.J i).toPitch.frame)ᶜ ∧
      readAt S rows v ℓ ρ p.m p.m (b.r i) (outside (b.J i).toPitch.frame)ᶜ := by
    obtain ⟨certificate⟩ := b.data i
    exact certificate.apply depth (beta_unit small p.r) mem
  have inside (i) : readAt S rows v ℓ ρ p.m p.m
      (Q.β p.r ^ p.d • ((b.J i).bit * (b.J i).y) - b.r i) (horizon ∩ b.result)ᶜ := by
    apply (pass i).1.mono
    intro z notin h
    apply notin
    exact ⟨h.1,Eq.mpr (congrFun (b.same i) z) h.2⟩
  have out (i) : readAt S rows v ℓ ρ p.m p.m (b.r i) (horizon ∩ b.resultᶜ)ᶜ := by
    apply (pass i).2.mono
    intro z notin h
    apply notin
    exact ⟨h.1,fun hz => h.2 (Eq.mp (congrFun (b.same i) z) hz)⟩
  have a : readAt S rows v ℓ ρ p.m p.m b.value (horizon ∩ b.result)ᶜ := by
    rw [b.identity]
    exact (b.agree.use.smul b.a).add
      ((readAt.sum (fun i _ => (inside i).smul (b.c i))).smul b.u)
  have c : readAt S rows v ℓ ρ p.m p.m b.value (horizon ∩ b.resultᶜ)ᶜ :=
    (b.vanish.use.smul b.a).sub
      ((readAt.sum (fun i _ => (out i).smul (b.c i))).smul b.u)
  apply (a.meet c).mono
  intro z hz hw
  by_cases hr : z ∈ b.result
  · exact hz.1 ⟨hw,hr⟩
  · exact hz.2 ⟨hw,hr⟩

end PieceData

/-- Only the two actual controlling rows are needed. -/
def permRows (rows : RowSet E (𝓞 K)) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ((1000:ℝ) • axis,permEntry (𝓞 K) π i j) ∈ rows ∧
    ((-1000:ℝ) • axis,permEntry (𝓞 K) π i j) ∈ rows

theorem scramble [Fintype E] [Encodable E] {π : E → Equiv.Perm (Fin n)}
    (h : permRows rows π) (x : Sig n E (𝓞 K))
    (hx : ∀ j, readAt S rows v ℓ ρ m m (x j) horizonᶜ) (i : Fin n) :
    readAt S rows v ℓ ρ m m (Resonance.scramble π x i) targetᶜ := by
  rw [scramble_apply_eq_sum]
  apply readAt.sum
  intro j _
  obtain ⟨a,b⟩ := h i j
  have ht := (FromRows.row a).meet (.row b)
  refine (ht.use (m:=m) (S:=S) (v:=v) (ℓ:=ℓ) (ρ:=ρ)).mul (hx j) ?_
  intro u hu y hy kill
  apply hy
  have eq : u 0 + y 0 = 1 := kill.1
  obtain ⟨f,g⟩ := hu
  simp only [mem_ofPred_eq,real_inner_smul_left,axis_inner] at f g
  change (0.9:ℝ) ≤ y 0 ∧ y 0 ≤ 1.1
  constructor <;> linarith



end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
