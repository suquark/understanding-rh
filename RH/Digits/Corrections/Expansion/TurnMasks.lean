module
public import RH.Digits.Corrections.Expansion.TurnDeck
import all RH.Digits.Corrections.Expansion.Expansion

/-! Keep the actual list of places and the product of residue alphabets.
A change of the original labels just permutes the fresh coordinates. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField OAI.NumberTheory.Transcendence.Tensor Primes Resonance
open DigitLabels ExactSites

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {p : Params} {C u n : ℕ}
  {X X' E F W : Type} [Fintype X'] [Finite F]
  {V : View Plane F} {x : X' → Fin n → F → 𝓞 K} {U : X' → Cell}
  {b : Bits Q p C u V n x U}

def Bits.Specified (b : Bits Q p C u V n x U) (g : X' → Finset Coord) : Prop :=
  ∃ (y : Bits.Places p.B ≃ b.Bit)
    (f : b.Fresh ≃ (Bits.Idx X' n (Bits.Places p.B) p → ZMod Q.q)),
    (∀ z l r, b.fresh.rel z l r ↔ ∀ k, z ∈ (g k.1).image point → f l k = f r k) ∧
    (∀ i, b.c (y i) = (Bits.weight i : 𝓞 K)) ∧
    (∀ a l i e, b.bit a l (y i) e = Bits.readBit K p.B i (x a l e.1)) ∧
    (∀ a l i j e, b.pad a l (y i) j e = Q.repOne (f e.2 (a,l,i,j))) ∧
    (∀ a l i j, b.bands (a,l,y i,j) = Bits.intervals Q.q p.m p.B u j)

theorem Bits.Specified.run {g : X' → Finset Coord} (ok : b.Specified g)
    (a : SeedBank.Sheet X W E n) (w : F ≃ E) (ix : X ≃ X')
    (grid : ∀ i, a.xGrid i = g (ix i))
    (read : ∀ i l e, a.x i l (w e) = chartIntegral K (x (ix i) l e))
    (rep : ZMod Q.q → ℤ) (rep_ok : ∀ z, rep z = chartIntegral K (Q.repOne z)) :
    let t := BitDeck.make Q.q p.m p.B u rep a
    ∃ (iy : t.Y ≃ b.Bit) (v : b.Fresh ≃ t.Fresh), t.Links b w ix iy v := by
  obtain ⟨iy,f,eq,coeff,signal,pad,bands⟩ := ok
  intro t
  let σ : Bits.Idx X n (Bits.Places p.B) p ≃ Bits.Idx X' n (Bits.Places p.B) p :=
    ix.prodCongr (Equiv.refl _)
  let v := f.trans (σ.symm.arrowCongr (Equiv.refl _))
  have value (e : b.Fresh) (k : Bits.Idx X n (Bits.Places p.B) p) : v e k = f e (σ k) := rfl
  refine ⟨iy,v,?_,?_,?_,?_,?_⟩
  · let : Finite X := Finite.of_equiv X' ix.symm
    let j := Bits.maskOrder a.keys.distinct n p.B
    let cells (k : Bits.Idx X n (Bits.Places p.B) p) := (a.xGrid k.1).image point
    have raw := (output_law j (DigitLabels.Labels.modular Q.q) cells (fun k => a.xGrid k.1)
      (fun _ _ => Finset.mem_image.symm)).pull v
    intro z l r
    refine (raw z l r).trans ?_
    rw [eq]
    change (∀ k, z ∈ cells k → v l k = v r k) ↔ _
    refine Iff.trans ?_ σ.surjective.forall.symm
    simp only [cells,value,grid]
    rfl
  · intro i
    erw [coeff i,map_intCast,Int.cast_id]
    rfl
  · intro i l z e
    change (Bits.readInteger p.B z (a.x i l (w e.1)) : ℤ) = _
    erw [signal _ _ z e,read]
    exact (map_natCast (chartIntegral K) _).symm
  · intro i l z j e
    change rep (v e.2 (i,l,z,j)) = _
    erw [pad _ _ z j e,value,rep_ok]
  · intro i l z j
    exact (bands _ _ _ _).symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
