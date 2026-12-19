import RH.Geometry.Reflection.Rows.Keep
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

variable {d : Distance X} {w : Finset X → ℝ} {S : Finset X} {a b c o z : X}

def inc (w : Finset X → ℝ) (x : X) (A : Finset X) := w (insert x A) - w A

namespace Good
variable (ok : Good d w)
include ok

lemma down {A B : Finset X} {x : X} (ha : A.Nonempty) (h : A ⊆ B) :
    inc w x B ≤ inc w x A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have h₁ := ok.sub _ _ (ha.mono hs)
  rw [Finset.insert_union, Finset.union_eq_right.mpr h] at h₁
  unfold inc
  linarith only [h₁,ok.mono _ _ hs]

lemma inc_le (a c z : X) :
    inc w z {a,c} ≤ (d z a - d a c + d c z) / 2 := by
  rw [inc,ok.pair]
  linarith only [ok.triple z a c]

lemma exchange (hs : S.Nonempty) (free : w (insert o S) ≤ w S)
    (seg : d z a + d o z = d a o)
    (h : inc w c {a,b} = inc w c ({a,b} ∪ S)) :
    inc w z {a,b} ≤ inc w z {a,c} := by
  have o₁ : inc w o ({a,b} ∪ S) ≤ inc w o S := ok.down hs Finset.subset_union_right
  have z₁ : inc w z (insert o ({a,b} ∪ S)) ≤ inc w z {a,o} :=
    ok.down (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
  have z₂ := ok.inc_le a o z
  have m₁ := ok.mono _ _ (Finset.insert_subset_insert z (Finset.subset_insert o ({a,b} ∪ S)))
  have m₂ := ok.mono _ _ (Finset.insert_subset_insert c (Finset.subset_insert z ({a,b} ∪ S)))
  have v : inc w c (insert z ({a,b} ∪ S)) ≤ inc w c {z,a,b} :=
    ok.down (Finset.insert_nonempty ..) (Finset.insert_subset_insert _ Finset.subset_union_left)
  have u : inc w z {c,a,b} ≤ inc w z {a,c} :=
    ok.down (Finset.insert_nonempty ..) (by simp [Finset.insert_subset_iff])
  unfold inc at *
  rw [Finset.insert_comm z c] at u
  linarith only [o₁,z₁,z₂,m₁,m₂,v,u,h,seg,free]

lemma opposite {b' : X} (hb : d a b + d a b' = d b b') (z : X) :
    d z a ≤ inc w z {a,b} + inc w z {a,b'} := by
  let A : Finset X := {z,a,b}
  let B : Finset X := {z,a,b'}
  have hcap : {z,a} ⊆ A ∩ B := by simp [A,B,Finset.insert_subset_iff]
  have hcup : {b,b'} ⊆ A ∪ B := by simp [A,B,Finset.insert_subset_iff]
  have u := (add_le_add (ok.mono _ _ hcup) (ok.mono _ _ hcap)).trans
    (ok.sub _ _ ((Finset.insert_nonempty ..).mono hcap))
  rw [ok.pair,ok.pair] at u
  rw [inc,inc,ok.pair,ok.pair]
  dsimp only [A,B] at u
  linarith only [u,hb]

lemma squares {b' c' : X} (hs : S.Nonempty) (free : w (insert o S) ≤ w S)
    (seg : d z a + d o z = d a o) (hb : d a b + d a b' = d b b')
    (hc : d a c = d a c')
    (h : inc w c {a,b} = inc w c ({a,b} ∪ S))
    (h' : inc w c' {a,b'} = inc w c' ({a,b'} ∪ S)) :
    d c a^2 + d c' a^2 ≤ d c z^2 + d c' z^2 := by
  have lo : 2*d a c ≤ d c z + d c' z := by
    linarith only [ok.opposite hb z,ok.exchange hs free seg h,ok.exchange hs free seg h',
      ok.inc_le a c z,ok.inc_le a c' z,hc]
  rw [ok.metric.comm c a,ok.metric.comm c' a,← hc]
  linarith only [mul_le_mul_of_nonneg_left lo (Rows.dNonneg ok.metric a c),
    sq_nonneg (d c z - d a c),sq_nonneg (d c' z - d a c)]

lemma chord {b' c' : X} {v e R : ℝ} (hs : S.Nonempty) (free : w (insert o S) ≤ w S)
    (v₀ : 0 < v) (small : 8*v ≤ R) (fee : 2*e ≤ v*R) (bound : d o a ≤ 2)
    (cat : Tested d v e) (between : Between d a o z v)
    (hb : d a b + d a b' = d b b') (hc : d a c = d a c')
    (h : inc w c {a,b} = inc w c ({a,b} ∪ S))
    (h' : inc w c' {a,b'} = inc w c' ({a,b'} ∪ S)) :
    2*d o a^2 ≤ d o c^2 + d o c'^2 + 2*R := by
  have seg : d z a + d o z = d a o := by
    rw [ok.metric.comm z a,ok.metric.comm o z,between.1,between.2]; ring
  have l := ok.squares hs free seg hb hc h h'
  have u := cat a o z c between
  have u' := cat a o z c' between
  unfold Square at u u'
  have cost : 2*v*d o a^2 ≤ R := by
    linarith only [small,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Rows.dNonneg ok.metric o a) bound 2) v₀.le]
  rw [ok.metric.comm o a,ok.metric.comm o c,ok.metric.comm o c']
  rw [ok.metric.comm o a] at cost
  apply le_of_mul_le_mul_left _ v₀
  linarith only [l,u,u',fee,mul_le_mul_of_nonneg_left cost v₀.le,
    mul_nonneg v₀.le (sq_nonneg (d c a)),mul_nonneg v₀.le (sq_nonneg (d c' a))]

lemma drop {t r e : ℝ} (hr : 0 < r) (cap : r ≤ 1/8) (ht : 0 < t) (tr : t ≤ r)
    (fee : e ≤ r*t) (cat : Tested d t e) (hab : d a b = 1) (between : Between d a b c t)
    (hb : d o b ≤ 1-6*r) :
    d o c ^ 2 + 3*(r*t) ≤ d o a ^ 2 := by
  have u := cat a b c o between
  unfold Square at u
  rw [hab] at u
  have bound : d o b ^ 2 ≤ 1-5*r := by
    linarith only [pow_le_pow_left₀ (Rows.dNonneg ok.metric o b) hb 2,
      mul_le_mul_of_nonneg_left cap hr.le,hr]
  linarith only [u,fee,mul_le_mul_of_nonneg_left bound ht.le,mul_le_mul_of_nonneg_left tr ht.le,
    mul_nonneg ht.le (sq_nonneg (d o a))]

end Good
end Vertical
end FiniteReflection
