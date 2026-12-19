import RH.Certificates.Moves.RawWin
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
namespace Certified.RationalRead.RawWin
open scoped Certified.RationalRead.Sparse

/-- Every pattern of two local letters is realized by an entry of the
original layout. The fee never has more entries than this layout. -/
theorem fee_size (D : Data) (ok : check D = true) : (fee D.1).n ≤ D.1.n := by
  classical
  let c := D.1
  rw [check,live_iff (RingEquiv.refl ℚ),Function.ne_iff] at ok
  obtain ⟨x,_⟩ := ok
  let g := (order c).get
  have inj : Function.Injective g := List.nodup_iff_injective_get.mp (List.nodup_dedup _)
  have two (i : Fin (order c).length) :
      ∃ a b, ¬ c.layout.rel (g i) a b := by
    change g i ∈ c.layout.supp
    rw [← support_iff]
    have h : g i ∈ order c := List.get_mem ..
    simpa [order,support] using h
  choose a b h using two
  let pick (r : Fin (order c).length → Bool) := Function.extend g
    (fun i => if r i then a i else b i) (fun _ => (x : Fin c.n))
  choose t ht using fun r => c.layout.glue x (pick r)
  have it : Function.Injective t := by
    intro r s eq
    funext i
    have z := ht r (g i)
    rw [eq] at z
    have w := c.layout.trans (c.layout.symm z) (ht s (g i))
    have pi (z : Fin (order c).length → Bool) : pick z (g i) = if z i then a i else b i :=
      inj.extend_apply (fun j => if z j then a j else b j) (fun _ => (x : Fin c.n)) i
    rw [pi,pi] at w
    cases u : r i <;> cases v : s i <;> try rfl
    · exact False.elim <| h i <| c.layout.symm <| by simpa [u,v] using w
    · exact False.elim <| h i <| by simpa [u,v] using w
  change 2^(order c).length ≤ c.n
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective t it

private def emptyC := gridBit (fun _ : Fin 0 => (0 : Grid))
private def mergedC := gridBit (fun _ : Fin 3 => (0 : Grid))
private def distinctC := gridBit (fun i : Fin 2 => (fun _ => (i.val : ℚ) : Grid))
#guard (fee emptyC).n == 1
#guard (fee mergedC).n == 2
#guard (fee distinctC).n == 4
#guard check ⟨mergedC,fun _ => 0⟩
#guard !(check ⟨mergedC,fun i => -mergedC.coeff i⟩)
end Certified.RationalRead.RawWin
