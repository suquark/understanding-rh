module
public import RH.Prices.Places.Columns.OffsetLinear
public import RH.Coefficients.Bose.Coeff

/-! Expand each tap exactly as often as its input degree requires. Repeated
names in the supplied enumeration never multiply the same tap twice. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis DigitLabels
namespace SectorSchema
namespace LinearRow
variable {X I L : Type}

def factors (a : Labels I) (d : I → ℕ) (f : I → Factor X) : List (Factor X) :=
  letI := a.eq
  a.all.dedup.flatMap fun i => List.replicate (d i) (f i)

variable {R : Type} [CommRing R]

theorem list_power (d : I → ℕ) (f : I → Factor X) (l : List I) :
    ((l.flatMap fun i => List.replicate (d i) (f i)).map poly).prod =
      (l.map fun i => (poly (f i) : MvPolynomial X R) ^ (d i)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_replicate,
      List.prod_replicate,List.map_cons,List.prod_cons,ih]

theorem value (T : Bose R L X) (r : Labels X) (a : Labels T.I)
    (f : T.I → Factor X) (l : L) (t : ℝ) (d : Graded.Deg X T.I)
    (h : ∀ j, poly (f j) = T.tap j l) :
    (entry r (factors a d.2 f) d.1:R) = (T.graded t 1).coeff l d := by
  let := a.eq
  let := a.census
  have ha : (Finset.univ : Finset T.I) = a.all.dedup.toFinset := by
    ext j
    simp [a.cover j]
  rw [correct,Bose.graded_coeff,Pi.one_apply,one_mul,MvPolynomial.coeff_coe]
  apply congrArg (fun p : MvPolynomial X R => p.coeff d.1)
  simp only [factors,list_power,h]
  rw [Bose.powers,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Finset.prod_apply,
    ha,List.prod_toFinset _ (List.nodup_dedup _)]
  simp only [Pi.pow_apply]

end LinearRow
end SectorSchema
end
