module
public import Supplement.Counting.NativeImages
public import RH.Tensor.Comparison.Uniform
import Mathlib.Tactic.Linarith

/-! Equivalence of the single-length criterion and the uniform list
condition. All choices of alphabet precede the length and height requests. -/
@[expose] public noncomputable section
namespace TensorBlocks
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Finset
open scoped Pointwise Classical

variable {K S X : Type} [Field K] [Fintype X] {V : Set (Obj K S)}
  {L : Layout S X} {u : X → K} {b c e : ℕ}

theorem Block.fixed (hb : 0 < b) (he : 0 < e) (h : Block V L u c e b) :
    BlockTests (Raw.of L u).obj V c e := by
  obtain ⟨W,rate,images⟩ := h
  let A : Alpha K S := (fun w => (b,(Raw.of (pl L b) w).obj)) '' (W : Set _)
  refine ⟨A,W.finite_toSet.image _,?_,b,hb,1,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨hb,binary_iff.mp (images w hw)⟩
  intro k hk
  obtain ⟨Z,pass,ok⟩ := rate k hk
  rw [pow_mul,←Raw.power_obj,←Raw.power_obj]
  let D := pl (pl L b) k
  apply Tests.ticket (X:=Fin k → Fin b → X) (L:=D) (t:=tpow (tpow u b) k)
  refine ⟨Z,?_,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,Nat.mul_comm b k]
    exact (amount he).mp pass.1
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := ok w hw
    refine ⟨Fin k,inferInstance,fun _ => b,fun j => (Raw.of (pl L b) (v j)).obj,
      fun _ => hb,fun j => ⟨v j,hv j,rfl⟩,by simp [Nat.mul_comm],?_⟩
    rw [← Raw.pi_obj]
    rfl
  · simpa only [dotProduct,Nat.cast_mul,Nat.mul_comm k b] using pass.2

theorem single_iff_uniform [Nonempty X] (fin : V.Finite) (live : Live V) :
    Once V (Raw.of L u).obj ↔ CertifiedSpan (Raw.of L u).obj V := by
  constructor
  · intro h
    apply CertifiedSpan.of_blocks live
    intro c e _ he
    obtain ⟨n,hn,r⟩ := all_images fin live h c e he
    exact (r n le_rfl).1.fixed hn he
  intro h c e _ he
  obtain ⟨A,_,ready,N,g⟩ := h.cheap c (1/(e:ℝ)) (by positivity) (by positivity)
  refine ⟨N+1,by omega,?_⟩
  rw [Nat.cast_mul,← inv_mul_eq_div,← one_div]
  exact (g _ (Nat.le_succ N)).mono (Ready.merge ready) le_rfl le_rfl

end TensorBlocks
