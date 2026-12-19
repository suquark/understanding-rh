module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RH.Tensor.Cost.Tensor
public import RH.Prices.Rules.Defs
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Prices.Joint.Cost
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! Reindexing a nonzero finite tensor does not change its coefficient
supremum. The underlying monoid already identifies locally permuted layouts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
variable {k K S X Y : Type} [Field k] [Field K] {v : AbsoluteValue k ℝ}
    {W : Finset S → ℝ} [Finite X] [Finite Y]

abbrev Live (K S : Type) [Field K] := ↥(nonZeroDivisors (Obj K S))

namespace Live

def of (L : Layout S X) (T : X → K) (ht : T ≠ 0) : Live K S :=
  ⟨(Raw.of L T).obj, mem_nonZeroDivisors_iff_ne_zero.mpr (Raw.obj_ne.mpr ht)⟩

theorem exists_raw (x : Live K S) :
    ∃ r : Raw K S, ∃ h : r.val ≠ 0, of r.lay r.val h = x := by
  obtain ⟨r,e⟩ := x.val.exists_rep
  have nn : r.val ≠ 0 := Raw.obj_ne.mp (e.symm ▸ nonZeroDivisors.ne_zero x.property)
  exact ⟨r, nn, Subtype.ext e⟩

omit [Finite X] [Finite Y] in
theorem prod_ne {T : X → K} {U : Y → K} (ht : T ≠ 0) (hu : U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu
  exact Function.ne_iff.mpr ⟨(x,y), mul_ne_zero hx hy⟩

theorem of_mul (L : Layout S X) (M : Layout S Y) {T : X → K} {U : Y → K}
    (ht : T ≠ 0) (hu : U ≠ 0) :
    of L T ht * of M U hu = of (L.prod M) (tmul T U) (prod_ne ht hu) :=
  Subtype.ext (Raw.prod_obj (Raw.of L T) (Raw.of M U)).symm

variable (w : AbsoluteValue K ℝ)

def amount : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r : Raw K S => logSup w r.val) (by
    intro r s e
    rcases (show r.Rel s from e) with ⟨p,_,hp⟩|⟨a,b⟩
    · apply le_antisymm
      · refine logSup_le w fun x => ?_
        rw [hp]
        exact entry_le_logSup w s.val _
      · refine logSup_le w fun y => ?_
        simpa only [hp,p.apply_symm_apply] using entry_le_logSup w r.val (p.symm y)
    · rw [(logSup_eq_bot w _).mpr a, (logSup_eq_bot w _).mpr b])

def lower (x : Live K S) : ℝ := (amount w x.val).unbotD 0

theorem lower_of (L : Layout S X) (T : X → K) (ht : T ≠ 0) :
    (lower w (of L T ht) : WithBot ℝ) = logSup w T := by
  change (((logSup w T).unbotD (0:ℝ) : ℝ) : WithBot ℝ) = _
  cases e : logSup w T
  · exact (ht ((logSup_eq_bot w T).mp e)).elim
  · rfl

end Live

omit [Finite X] in
theorem map_ne (i : k →+* K) {T : X → k} (ht : T ≠ 0) : i ∘ T ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  exact Function.ne_iff.mpr ⟨x,(map_ne_zero i).mpr hx⟩

inductive Kernel (S : Type) (w : AbsoluteValue K ℝ) : Live K S → Live K S → Prop
  | intro {X Y : Type} [Fintype X] [Finite Y] (L : Layout S X) (M : Layout S Y)
      (T : X → K) (U : Y → K) (ht : T ≠ 0) (hu : U ≠ 0)
      (f : X × Y → K) (pure : (L.prod M).Pure f) (small : ∀ x, w (f x) ≤ 1)
      (eq : ∀ y, U y = ∑ x, T x * f (x,y)) :
      Kernel S w (Live.of L T ht) (Live.of M U hu)

inductive SumRow (K : Type) [Field K] (W : Finset S → ℝ) :
    Live K S → Live K S → Live K S → ℝ → Prop
  | intro {X : Type} [Finite X] (s : Finset S) (hs : s.Nonempty)
      (L : Layout S X) (hl : L.supp ⊆ s)
      (T U : X → K) (ht : T ≠ 0) (hu : U ≠ 0) (h : T+U ≠ 0) :
      SumRow K W (Live.of L (T+U) h) (Live.of L T ht) (Live.of L U hu)
        (W s * Real.log 2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent
