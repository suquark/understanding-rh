import RH.Geometry.Reflection.Rows.Triangle
import RH.Prices.Fractions.ConvexRows
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K : Type} [Field K]

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open Capacity
namespace Vertical
variable {X : Type} [DecidableEq X]

def Square (d : Distance X) (a b c z : X) (t e : ℝ) :=
  d z c ^ 2 ≤ (1-t) * d z a ^ 2 + t * d z b ^ 2 - t*(1-t)*d a b ^ 2 + e

def Curvature (K : Type) [Field K] :=
  ∀ {I : Type} [Fintype I] (A : Rows K I) (a b c z : I) {t : ℝ}, t ∈ Set.Icc 0 1 →
    A.sees (fun d => Between d a b c t) → ∀ e : ℝ, 0 < e →
      A.sees (fun d => Square d a b c z t e)

def Tested (d : Distance X) (t e : ℝ) :=
  ∀ a b c z : X, Between d a b c t → Square d a b c z t e

omit [DecidableEq X] in
lemma test [Fintype X] (cat : Curvature K) (A : Rows K X) {t e : ℝ}
    (ht : t ∈ Set.Icc 0 1) (he : 0 < e) : A.sees (fun d => Tested d t e) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun c => eventually_all.mpr fun z => ?_
  let P (d : Distance X) := ¬(Between d a b c t → Square d a b c z t e)
  by_contra bad
  have h : ∃ᶠ p in A.rows, P (distTable p) := not_eventually.mp bad
  have here := Rows.here (A:=A) (P:=P) h
  have fill : (A.refine h).sees fun d => Between d a b c t := here.mono fun _ v =>
    (not_imp.mp v).1
  obtain ⟨q,no,r⟩ := (here.and (cat (A.refine h) a b c z ht fill e he)).exists
  exact (not_imp.mp no).2 r

structure Good (d : Distance X) (w : Finset X → ℝ) : Prop where
  metric : IsPseudo d
  mono : ∀ A B, A ⊆ B → w A ≤ w B
  sub : ∀ A B, (A ∩ B).Nonempty → w (A ∪ B) + w (A ∩ B) ≤ w A + w B
  pair : ∀ a b, w {a,b} = d a b
  triple : ∀ a b c, w {a,b,c} ≤ (d a b + d b c + d c a)/2

lemma good [Fintype X] {F : Filter (Obj K X → ℝ)}
    (law : Sheet F id) (cap : Bounded F) (st : Settled F id) :
    ∀ᶠ p in F, Good (distTable p) (width p) := by
  have hm : ∀ᶠ p in F, ∀ A B, A ⊆ B → width p A ≤ width p B := by
    refine eventually_all.mpr fun A => eventually_all.mpr fun B => ?_
    by_cases h : A ⊆ B
    · exact (mono law h).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ m => False.elim (h m)
  have hs : ∀ᶠ p in F, ∀ A B : Finset X, (A ∩ B).Nonempty →
      width p (A ∪ B) + width p (A ∩ B) ≤ width p A + width p B := by
    refine eventually_all.mpr fun A => eventually_all.mpr fun B => ?_
    by_cases h : (A ∩ B).Nonempty
    · exact (submod law cap st h).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ m => False.elim (h m)
  filter_upwards [Unfixed.pseudo law,hm,hs,eventually_all.mpr fun a =>
    eventually_all.mpr (pair law a),eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr (three law cap st a b)] with p hp l s r z
  exact ⟨hp,l,s,r,z⟩

end Vertical
end FiniteReflection
