module
public import RH.Digits.Recovery.Geometry.ExactPulse
public import RH.Digits.Recovery.Geometry.ExactTips
public import RH.Digits.Recovery.Splitting.Tree

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
open OAI.NumberTheory.Transcendence.Tensor Resonance

@[expose] public section

def count (b : ℚ) : ℕ := ⌈2*b^130/(b^250)⁻¹⌉₊

def cut (b : ℚ) (n j : ℕ) : ℚ := -(b^130) + (2*b^130/(n:ℚ))*j

def normal (b : ℚ) (n j : ℕ) : Coord := ![-cut b n j,1]

def normals {n : ℕ} (b : ℚ) : Fan.Bin n → Finset Coord
  | .back => {-(![1,0] : Coord)}
  | .low => {![1,0], -normal b n 0}
  | .mid i => {![1,0], normal b n i.castSucc, -normal b n i.succ}
  | .high => {![1,0], normal b n n}

def wall {n : ℕ} (b : ℚ) (i : Fan.Bin n) : Finset Coord :=
  (normals b i).biUnion (tips (b^5000))

open scoped Classical

variable {q : ℕ} {p : Params q} {b : ℚ}

def Surface (W : Walls p) : Prop :=
  ∀ i, W.sites i = (p.fan.sides i).biUnion (Fan.tips p.W)

theorem count_spec (e : (b:ℝ) = p.B) : count b = p.count := by
  have h : ((2*b^130/(b^250)⁻¹ : ℚ) : ℝ) = 2*p.U/p.wf := by
    push_cast
    rw [e]
    rfl
  rw [count,p.count_eq,← h]
  apply le_antisymm
  · rw [Nat.ceil_le, ← Rat.cast_le (K := ℝ), Rat.cast_natCast]
    exact Nat.le_ceil _
  · rw [Nat.ceil_le, ← Rat.cast_natCast, Rat.cast_le]
    exact Nat.le_ceil _

theorem cut_spec (e : (b:ℝ) = p.B) (j : Fin (p.count+1)) :
    (cut b p.count j : ℝ) = p.fan.cut j := by
  unfold cut
  push_cast
  rw [e]
  rfl

theorem normal_spec (e : (b:ℝ) = p.B) (j : Fin (p.count+1)) :
    point (normal b p.count j) = p.fan.normal j := by
  rw [normal,point_pair,Rat.cast_neg,Rat.cast_one,cut_spec e]
  ext k
  fin_cases k <;> simp [Fan.normal, Params.fan]

theorem normals_spec (e : (b:ℝ) = p.B) (i : Fan.Bin p.count) :
    (normals b i).image point = p.fan.sides i := by
  cases i <;>
    simp only [normals,Fan.sides,Finset.image_insert,Finset.image_singleton,point_neg,
      point_pair,Rat.cast_one,Rat.cast_zero,normal_spec e] <;> try rfl
  · rw [← normal_spec e 0]
    rfl
  · rw [← normal_spec e (Fin.last _)]
    rfl

theorem combine (D : Finset Coord) (z : ℚ) :
    (D.biUnion (tips z)).image point = (D.image point).biUnion (Fan.tips z) := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert x d _ ih =>
    rw [Finset.biUnion_insert, Finset.image_union, tips_spec, ih, Finset.image_insert,
      Finset.biUnion_insert]

theorem wall_spec (e : (b:ℝ) = p.B) {W : Walls p} (hs : Surface W) (i : p.Bin) :
    (wall b i).image point = W.sites i := by
  unfold wall
  erw [combine,normals_spec e i,Rat.cast_pow,e,hs i]
  rfl

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.ExactSites
