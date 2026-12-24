import RH.Digits.Depth.BinaryDepthTable

/-!
A slice comprises one retained residue and two discarded residues for a
selected pair. They sum to the product and satisfy the support bounds
on cells in the current view. An omitted pair uses only zeros.
-/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare BinaryConvex BinaryProfile
noncomputable section

variable {E : Type} {V : View Plane E} {p : BinarySquare.Profile}
variable {br : Bool} {G : Grid p} {I J : Bin} {x y : E → ZMod 2}

def Covered (V : View Plane E) (x : E → ZMod 2) (S : Region) : Prop :=
  ∃ K : Cell, V.center.HoldsOn K x ∧ ∀ P, S P → 5 ≤ weight K P

theorem Covered.read {S : Region} {D : Depth 2 E} {γ : ℝ} {hγ : 0 ≤ γ}
    (h : Covered V x S) (hs : D.Supports V) (h₁ : γ ≤ 1) :
    (rules D hγ).on (D.ι x) S five := by
  obtain ⟨K,hk,b⟩ := h
  exact Rules.restrict (held hs hk h₁) b

structure Slice (V : View Plane E) (G : Grid p) (br : Bool) (I J : Bin) (x y : E → ZMod 2) where
  w : E → ZMod 2
  other : Fin 2 → E → ZMod 2
  skip : ¬G.pass br I J → w = 0
  total : G.pass br I J → x*y = w + ∑ k, other k
  keep : G.pass br I J → ∀ {D : Depth 2 E} {γ : ℝ} {hγ : 0 ≤ γ},
    D.Supports V → γ ≤ 1 → (rules D hγ).on (D.ι w) (fun P => p.pair P ∧ ¬G.sector I J P) five
  drop : G.pass br I J → ∀ k, Covered V (other k) (fun P => p.pair P ∧ G.sector I J P)

namespace Slice

def omitted (no : ¬G.pass br I J) : Slice V G br I J x y where
  w := 0
  other _ := 0
  skip _ := rfl
  total h := (no h).elim
  keep h := (no h).elim
  drop h := (no h).elim

def cut {D : Depth 2 E} {γ : ℝ} {hγ : 0 ≤ γ} {a b : Packet (rules D hγ) p}
    (t : Slice V G br I J x y) (hs : D.Supports V) (h₁ : γ ≤ 1)
    (ha : a.x = D.ι x) (hb : b.x = D.ι y)
    (lx : G.Local a I) (ly : G.Local b J)
    (A B : Prop) (ok : G.pass br I J → A ∧ B)
    (left : A → G.valid I → I.hi ≤ -G.g)
    (right : B → G.valid J → G.g ≤ J.lo) :
    Cut G.g br (a.pick A) (b.pick B) :=
  Grid.cut br A B lx ly ok left right (D.ι t.w) (fun i => D.ι (t.other i))
    (fun no => by rw [t.skip no, map_zero])
    (fun h => by rw [ha,hb,← map_mul,t.total h,map_add,map_sum])
    (fun h => t.keep h hs h₁) (fun h k => (t.drop h k).read hs h₁)

end Slice

set_option maxRecDepth 4000

open BinaryCompute (Params low high)
open BinaryChoice (bin)
variable {n : ℕ} {v : Params}

structure Tables (s : Fans v n V) where
  pos : ∀ i j k, Slice V (BinaryChoice.grid v) true (bin v j) (bin v k)
    ((s.packets true).val j i) ((s.packets true).val k i)
  neg : ∀ i j k, Slice V (BinaryChoice.grid v) false (bin v j) (bin v k)
    ((s.packets false).val j i) ((s.packets false).val k i)

namespace Tables
variable {s : Fans v n V} (t : Tables s)

def positive : Word E n := fun e i => ∑ j, ∑ k, (t.pos i j k).w e
def negative : Word E n := fun e i => ∑ j, ∑ k, (t.neg i j k).w e
def selected := permuted s.π t.positive - t.negative

variable [Nonempty E]

def left : s.source.Positive := by
  intro i j k
  exact (t.pos i j k).cut (a := (s.source.positiveFan i).piece j)
    (b := (s.source.positiveFan i).piece k) s.supports (gamma_le v.B v.precision_min) rfl rfl
    (wall_local (s.packets true).walls j rfl) (wall_local (s.packets true).walls k rfl)
    (¬high v true j) (high v true k)
    (fun h => ⟨fun e => BinaryCompute.high_not_low e (BinaryChoice.pass_groups v true h).1,
      (BinaryChoice.pass_groups v true h).2⟩)
    (fun a h => (BinaryChoice.valid_low v true h).mp
      (BinaryCompute.low_of_not_high v true ((BinaryChoice.valid v j).mp h) a))
    (fun b h => (BinaryChoice.valid_high v true h).mp b)

def right : s.source.Negative := by
  intro i j k
  exact (t.neg i j k).cut (a := (s.source.negativeFan i).piece j)
    (b := (s.source.negativeFan i).piece k) s.supports (gamma_le v.B v.precision_min) rfl rfl
    (wall_local (s.packets false).walls j rfl) (wall_local (s.packets false).walls k rfl)
    (¬high v false j) (¬¬high v false k)
    (fun h => ⟨fun e => BinaryCompute.high_not_low e (BinaryChoice.pass_groups v false h).1,
      not_not.mpr (BinaryChoice.pass_groups v false h).2⟩)
    (fun a h => (BinaryChoice.valid_low v false h).mp
      (BinaryCompute.low_of_not_high v false ((BinaryChoice.valid v j).mp h) a))
    (fun b h => (BinaryChoice.valid_high v false h).mp (not_not.mp b))

def scheme := s.source.build t.left t.right

theorem plus_eq (i : Fin n) : t.scheme.plus i = s.model.ι (fun e => t.positive e i) := by
  change (∑ j, ∑ k, s.model.ι ((t.pos i j k).w)) = _
  simp_rw [← map_sum]
  apply congrArg s.model.ι
  funext e
  simp [positive, Finset.sum_apply]

theorem minus_eq (i : Fin n) : t.scheme.minus i = s.model.ι (fun e => t.negative e i) := by
  change (∑ j, ∑ k, s.model.ι ((t.neg i j k).w)) = _
  simp_rw [← map_sum]
  apply congrArg s.model.ι
  funext e
  simp [negative, Finset.sum_apply]

theorem selected_eq (i : Fin n) :
    t.scheme.selected i = s.model.ι (fun e => t.selected e i) := by
  change act s.model s.π t.scheme.plus i - t.scheme.minus i = _
  rw [funext t.plus_eq, t.minus_eq, act_actual, ← map_sub]
  rfl

end Tables

end
end UniformDigits.BinaryDepth
