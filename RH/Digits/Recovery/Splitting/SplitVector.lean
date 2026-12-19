module
public import RH.Digits.Recovery.Splitting.SplitOrdered

/-! Both components of each input are integers. A vector split scans the
lanes in index order. It processes the first component of a lane before
the second. The final transpose groups the answers by output sector. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open IntegerPad IntegerPad.Pass Birth DigitLabels NumberField

abbrev Vector (n : ℕ) := Fin n → ℤ × ℤ

variable {X Y A : Type} {n : ℕ} {S : State}

def columns [Zero A] (n : ℕ) (u : Program A) : Pass (Vector n) (Fin n → A × A) :=
  Pass.ordered (Labels.fin n) (fun _ => both u)

theorem columns_ok [Zero A] [Zero X] (u : Program A)
    (left right : Fin n → S.E → ℤ) (code : X → A) (zero : code 0 = 0)
    (ε : ℝ) (L R : Fin n → (T : State) → Hom S T → (T.E → X) → Prop)
    (l : ∀ i T (f : Hom S T), Exec u (left i ∘ f) code ε (fun U g => L i U (f.trans g)))
    (r : ∀ i T (f : Hom S T), Exec u (right i ∘ f) code ε (fun U g => R i U (f.trans g))) :
    Exec (columns n u) (fun e i => (left i e,right i e)) (entries (double code))
      (n * (ε+ε)) (fun T f x => ∀ i,
        L i T f (fun e => (x e i).1) ∧ R i T f (fun e => (x e i).2)) := by
  let L' (i : Fin n) T (f : Hom S T) (z : T.E → X × X) :=
    L i T f (Prod.fst ∘ z) ∧ R i T f (Prod.snd ∘ z)
  have h := ordered_ok (Labels.fin n) (fun _ => both u)
    (fun e i => (left i e,right i e)) (double code)
    (show double code 0 = 0 from Prod.ext zero zero)
    (fun _ => ε+ε) L' (fun i T f =>
      both_ok u (fun e => (left i (f e),right i (f e))) code
        (fun U g => L i U (f.trans g)) (fun U g => R i U (f.trans g)) (l i T f)
        (fun U g => r i U (f.trans g)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact h

def transpose {I X : Type} (z : Fin n → (I → X) × (I → X)) (i : I) (j : Fin n) :=
  ((z j).1 i,(z j).2 i)

def sides {X : Type} (z : Fin n → (X × X) × (X × X)) :=
  (fun i => ((z i).1.1,(z i).2.1),fun i => ((z i).1.2,(z i).2.2))

def packets (b : ℚ) (m : ℕ) (s : Finset ExactSites.Coord) (n : ℕ) :
    Pass (Vector n) (Bin m → Vector n) := write (columns n (sectors b m s)) transpose

def gap (b : ℚ) (n : ℕ) : Pass (Vector n) (Vector n × Vector n) :=
  write (columns n (halves b)) sides

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

def vector (v : Fin n → 𝓞 K × 𝓞 K) : Vector n :=
  entries (double (chartIntegral K)) v

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open Resonance
open scoped Classical

variable {q : ℕ} {p : Params q} {b : ℚ}

theorem upward_spec (e : (b:ℝ) = p.B) : (upward b).image point = insert p.upTip p.common := by
  rw [upward, Finset.image_insert, common_spec e, point_pair]
  push_cast
  rw [e]
  rfl

theorem downward_spec (e : (b:ℝ) = p.B) : (downward b).image point = insert p.downTip p.common := by
  rw [downward, Finset.image_insert, common_spec e, point_pair]
  push_cast
  rw [e]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
end
