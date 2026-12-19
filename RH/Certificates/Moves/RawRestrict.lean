module
public import RH.Certificates.Tables.ReadCore
public import RH.Certificates.Tables.SparsePrime

/-! Rational witnesses for the global restriction comparison. Unlike local
prime checks, neither table has to be live and no norm bound is imposed. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget

namespace Certified.RationalRead.RawRestrict
open scoped Certified.RationalRead.Sparse
variable (c d : RawCode)

abbrev Witness := Kernel Grid (Fin c.n) (Fin d.n)

def accept (u : Witness c d) : Bool :=
  u.check (rel c) (rel d) c.coeff d.coeff

def wins (n : ℕ) : Bool :=
  match Encodable.decode (α:=Witness c d) n with
  | some u => accept c d u
  | none => false

theorem encode_wins (u : Witness c d) :
    wins c d (Encodable.encode u) = accept c d u := by
  simp only [wins,Encodable.encodek]

variable {K : Subfield ℂ} (w : ℚ ≃+* K)
theorem accept_iff (w : ℚ ≃+* K) (c d : RawCode) :
    (seen w c).Res (seen w d) ↔ ∃ u, accept c d u = true := by
  have grid : (seen w c).Res (seen w d) ↔ (c.obj w).Res (d.obj w) := by
    constructor
    · intro h
      simpa only [seen,as_named] using h.map index
    · exact fun h => h.map Survey.site
  exact grid.trans (res_iff w c.layout d.layout c.coeff d.coeff
    (rel c) (rel d) (rel_iff c) (rel_iff d))

theorem wins_iff (w : ℚ ≃+* K) (c d : RawCode) :
    (seen w c).Res (seen w d) ↔ ∃ n : ℕ, wins c d n = true := by
  rw [accept_iff]
  constructor
  · rintro ⟨u,ok⟩
    exact ⟨_, (encode_wins c d u).trans ok⟩
  rintro ⟨n,ok⟩
  unfold wins at ok
  split at ok
  · exact ⟨_,ok⟩
  · contradiction

end Certified.RationalRead.RawRestrict
end
