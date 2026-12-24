import Supplement.Sector.TicketPayment
import Supplement.Sector.TicketSpot
import Supplement.Sector.TicketCoefficients

/- Compile the actual coefficient tensor, including the local information
   of every copy. The two input vectors contain total powers and row degrees. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Thermal.Witness
open UniformDigits.BinomialRead NumberField
open Certified Certified.Watch OneTarget ExactPrice

namespace TicketInput
variable {K : Subfield ℂ} {L I X J : Type} [Fintype L] [Encodable L]
    [Fintype I] [DecidableEq I] [Encodable I] [Finite X] [Finite J]

def issueSector (P : Placed L) (R : Profile I) (f : Coeff L I)
    (N : ℕ) (a d : I → ℕ) : RawCode × Amount :=
  ((sectorSites P R N a d).code
    (fun x => ∏ k, f (x.1 k) (power x.2 k) (degree x.2 k)), price R a d)

/-- The full product of local colours equals the expanded ordinary array.
    The computation uses the short indices I. The equivalence to the original
    rows X and taps J appears only in the proof. -/
theorem issued (w : ℚ ≃+* K) (P : Placed L) (R : Profile I) (f : Coeff L I)
    (B : Graded K L X J) (er : I ≃ X) (et : I ≃ J) (hP : P.Names B.label)
    (hT : ∀ i, Survey.site (R.tap i) = B.tap (et i))
    (hR : ∀ i, Survey.site (R.row i) = B.row (er i))
    (hf : ∀ l (D : Graded.Deg X J), (f l (D.2 ∘ et) (D.1 ∘ er) : K) = B.coeff l D)
    (N : ℕ) (D : Graded.Deg X J) :
    RationalRead.seen w (issueSector P R f N (D.2 ∘ et) (D.1 ∘ er)).1 =
      seen (B.sectorView N D) (B.sector N D) := by
  let φ := Equiv.prodCongr (Equiv.refl (Fin N → L)) (assignEquiv er et N D)
  let q := sectorSites P R N (D.2 ∘ et) (D.1 ∘ er)
  have named : q.Same (B.sectorView N D) φ := sectorSites_ok P R B er et hP hT hR N D
  refine Placed.code_ok named w
    (fun x => ∏ k, f (x.1 k) (power x.2 k) (degree x.2 k)) (B.sector N D) ?_
  intro x
  rw [Int.cast_prod, Graded.sector]
  refine Finset.prod_congr rfl ?_
  intro k _
  have hp : power x.2 k = ((assignEquiv er et N D x.2) k).2 ∘ et :=
    funext (power_eq er et N D x.2 k)
  have hd : degree x.2 k = ((assignEquiv er et N D x.2) k).1 ∘ er :=
    funext (degree_eq er et N D x.2 k)
  rw [hp,hd]
  exact hf (x.1 k) ((assignEquiv er et N D x.2) k)


open Bin
variable {ι : Type} [Fintype ι]

/-- The integer printer and the actual rational binomial array give
the same tensor and score for each total degree and each copy count. -/
theorem issue_binomial (w₀ : ℚ ≃+* K) (ρ : 𝓞 ℚ →+* K) (P : Placed L)
    (V : View Plane L) (hP : P.Names V) (A : ι → Intervals) (n w H : ℕ)
    (z : I → L → ℤ) (j : I → ℕ)
    (z' : Rows.Index A n w → L → ℤ) (j' : Rows.Index A n w → ℕ)
    (φ : I ≃ Rows.Index A n w) (hz : ∀ i, z i = z' (φ i)) (hj : ∀ i, j i = j' (φ i))
    (t : ℝ) (R : Profile I)
    (hR : R.Names t (Rows.row A n w H ∘ φ) (Rows.loc A n w H ∘ φ))
    (N : ℕ) (D : Graded.Deg (Row A n w H) (Tap A n w H)) :
    let B : Graded K L (Row A n w H) (Tap A n w H) := data ρ V (Rows.mask A n w H) (letters (𝓞 ℚ) z' j') t
    let out := issueSector P R (coeff z j) N
      (D.2 ∘ φ.trans (tapEquiv A n w H)) (D.1 ∘ φ.trans (rowEquiv A n w H))
    RationalRead.seen w₀ out.1 = seen (B.sectorView N D) (B.sector N D) ∧
      out.2.val = B.score D := by
  intro B out
  let T := (V.maskBose (Rows.mask A n w H) (letters (𝓞 ℚ) z' j')).map ρ
  let er := φ.trans (rowEquiv A n w H)
  let et := φ.trans (tapEquiv A n w H)
  have row : T.row ∘ er = Rows.row A n w H ∘ φ :=
    funext fun i => Rows.row_eq A n w H (φ i) (rowUnique A n w H (φ i)).default
  have loc : T.loc ∘ et = Rows.loc A n w H ∘ φ :=
    funext fun i => Rows.loc_eq A n w H (φ i) (headUnique A n w H (φ i)).default
  have names : R.Names t (T.row ∘ er) (T.loc ∘ et) := by rw [row,loc]; exact hR
  refine ⟨issued w₀ P R (coeff z j) B er et hP (fun i => (names i).1)
    (fun i => (names i).2.1) ?_ N D,price_ok R er et t T.row T.loc names D⟩
  intro l d
  change (coeff z j l ((d.2 ∘ tapEquiv A n w H) ∘ φ) ((d.1 ∘ rowEquiv A n w H) ∘ φ) : K) = _
  rw [coeff_relabel z j z' j' φ hz hj]
  exact coeff_ok ρ V A n w H z' j' t l d

end TicketInput
