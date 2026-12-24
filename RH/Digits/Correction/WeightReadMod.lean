import RH.Digits.Correction.PositiveRead

/-! One transfer of the full residue suffices at the two row sites. -/
namespace UniformDigits.Weight.Read
open PositiveRead (Rules Spoke)
variable {K I : Type*} {q : ℤ} {H : Rules K I q}
variable {U N V R : K} {p y z b : I → ℤ}

/-- The common sum is available throughout the hull. At R we can
also subtract the known residue of b to obtain the next residue of z. -/
theorem row {M : ℤ} (e : ℕ) (hm : M=q^e)
    (hp : H.read U p) (hy : H.read N y)
    (hz : H.read V z) (hb : H.read R (fun i => b i % M))
    (left : Spoke (H.support N)) (right : Spoke (H.support R))
    (eq : ∀ i, M ∣ p i + y i - (z i+b i))
    (cover : ∀ a, max (H.support N a) (H.support R a) ≤
      max (min (H.support U a) (H.support N a)) (min (H.support V a) (H.support R a))) :
    H.read (H.hull N R) (fun i => (p i+y i) % M) ∧ H.read R (fun i => z i % M) := by
  subst M
  have same (i : I) : (p i+y i) % q^e = (z i+b i%q^e) % q^e := by
    rw [Int.add_emod_emod]
    exact (Int.modEq_iff_dvd.mpr (eq i)).symm
  have both := H.residue e hp hy hz hb left right same cover
  refine ⟨both, ?_⟩
  have right := H.shrink (V := R) both (fun a => by rw [H.support_hull]; exact le_max_right ..)
  have out := H.localOp right hb (fun a c => (a-c)%q^e)
  simpa only [same,Int.emod_sub_emod,add_sub_cancel_right] using out

/-- The common first piece on two sites can be read throughout their hull. -/
theorem earlier_mod (hu : H.read U p) (hv : H.read V p)
    (cover : ∀ a, H.support N a ≤ max (H.support U a) (H.support V a)) :
    H.read N p := by
  exact H.shrink (H.merge hu hv) (fun a => by rw [H.support_hull]; exact cover a)

end UniformDigits.Weight.Read
