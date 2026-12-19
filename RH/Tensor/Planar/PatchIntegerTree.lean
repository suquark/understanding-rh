module

public import RH.Tensor.Planar.PatchDecoder
import Mathlib.Tactic.Ring

/-!
Converting integer vertex tables on an ordered binary tree into actual
signed disk networks. The proof uses the existing disk constructors
Decoder.leaf, Decoder.fork and Decoder.finish, without extracting a
generating set of slices.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.DirectTree

open Crossing
open scoped BigOperators

variable {w s d C : ℕ}

abbrev Table (w s d : ℕ) := Bdy w s → Label d → ℤ

def join (L R : Table w s d) (g : Label d → Label d → Label d → ℤ) : Table w s d :=
  fun x k => ∑ i, (∑ j, g i j k * R x j) * L x i

def Expanded (C : ℕ) (l : List (Fin s)) (A : Table w s d) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (M : I → Table w s d) (u : I → ℕ),
    Fintype.card I ≤ (w*C+1)^(2*l.length-1) ∧ 0 < l.length ∧
    (∀ i, Decoder l (M i)) ∧
    ∀ x k, A x k = ∑ i, (2:ℤ)^(u i) * M i x k

theorem leaf (a : Fin s) (g : Msg w → Label d → ℤ)
    (hg : ∀ t k, |g t k| ≤ 2^(w*C)) :
    Expanded C [a] (fun x k => g (x a) k) := by
  choose f hf he using fun t k => exists_digits (w*C) _ (hg t k)
  exact ⟨Fin (w*C+1), inferInstance, fun j x i => f (x a) i j,
    Fin.val, by simp, by simp, fun j =>
      Decoder.leaf a (fun t i => f t i j) (fun _ _ => hf ..), fun x i => he (x a) i⟩

theorem trilinear {I J K U : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype U]
    (u : I → ℕ) (v : J → ℕ) (t : K → ℕ) (g : K → U → U → ℤ)
    (A : I → U → ℤ) (B : J → U → ℤ) :
    ∑ i, (∑ j, (∑ c, (2:ℤ)^(t c) * g c i j) * ∑ b, (2:ℤ)^(v b) * B b j) *
          ∑ a, (2:ℤ)^(u a) * A a i =
    ∑ a, ∑ b, ∑ c, (2:ℤ)^(u a+(v b+t c)) * ∑ i, (∑ j, g c i j * B b j) * A a i := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h (f : U → J → K → ℤ) :
      ∑ j, ∑ b, ∑ c, f j b c = ∑ b, ∑ c, ∑ j, f j b c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
  simp_rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [pow_add]
  ring


theorem fork {l r : List (Fin s)} {L R : Table w s d}
    (hL : Expanded C l L) (hR : Expanded C r R)
    (g : Label d → Label d → Label d → ℤ) (hg : ∀ i j k, |g i j k| ≤ 2^(w*C)) :
    Expanded C (l++r) (join L R g) := by
  obtain ⟨I,iI,M,u,hi,hl,hM,eM⟩ := hL
  obtain ⟨J,iJ,N,v,hj,hr,hN,eN⟩ := hR
  choose f hf he using fun i j k => exists_digits (w*C) _ (hg i j k)
  let G (c : Fin (w*C+1)) := fun i j k => f i j k c
  refine ⟨I × J × Fin (w*C+1), inferInstance, fun z =>
    join (M z.1) (N z.2.1) (G z.2.2),
    fun z => u z.1 + (v z.2.1 + z.2.2.val), ?_, by simp; omega,
    fun z => Decoder.fork (hM _) (hN _) _ (fun _ _ _ => hf ..), ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, List.length_append,
      show 2*(l.length + r.length)-1 = 2*l.length-1 + (2*r.length-1 + 1) by omega,
      pow_add, pow_succ]
    exact Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hj)
  · intro x k
    simp_rw [Fintype.sum_prod_type, join, he, eM, eN]
    exact trilinear u v Fin.val (fun c i j => f i j k c)
      (fun a => M a x) (fun b => N b x)

theorem complete {A : Table w s d} (ha : Expanded C (List.ofFn id) A)
    (k : Label d) (e : ℤ) :
    ∃ (I : Type) (_ : Fintype I) (T : I → Piece s),
    Fintype.card I ≤ (w*C+1)^(2*s-1) ∧
    (∀ i, (∀ v, ((T i).rule v).Small (3*d+2*w)) ∧ (T i).onBoundary w) ∧
    ∀ x, (2:ℝ)^e * (A x k : ℝ) = ∑ i, (2:ℝ)^(T i).e * ((T i).eval (encode x) : ℝ) := by
  obtain ⟨I,iI,M,u,hc,_,hM,he⟩ := ha
  let g (i : Label d) : ℤ := if i = k then 1 else 0
  have hg i : |g i| ≤ 1 := by unfold g; split <;> simp
  choose T hT hS hV using fun i => (hM i).finish g hg (e+u i)
  have eq (i : I) (x : Bdy w s) : (T i).eval (encode x) = M i x k := by
    rw [hV]
    simp [g,ite_mul]
  refine ⟨I,iI,T,by simpa using hc,hS,?_⟩
  intro x
  rw [he]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Finset.mul_sum,
    hT, eq, zpow_add₀ (show (2:ℝ) ≠ 0 by norm_num), zpow_natCast, mul_assoc]


end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.DirectTree
