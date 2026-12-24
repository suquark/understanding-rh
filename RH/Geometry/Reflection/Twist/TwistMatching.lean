module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Reflection.Twist.TwistControlled

/-!
# Pairing word choices through a permutation

The payload of a twisted wire is a permutation of lanes between its
ends. We show that applying fixed linear maps from each side can
produce controlled vectors at both ends. Moreover the word choices
at each side are independent. The pair of word choices is used as
the list index so we retain exactly these choices as tags.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N D I X : Type} [Field K] {S : Finset Plane} {Q : Plane}

/-- Wire between copies of Q. -/
abbrev spanWire (K : Type) [Field K] (S : Finset Plane) (Q : Plane) (D : Type) [Finite D] :=
  Raw.edge K (page1 S Q) (page2 S Q) D

section Contract

variable [Fintype N] [Fintype D] (htip : Q ∉ S)
include htip

/-- Contract fixed linear forms on the left and right ends of the wire lanes. -/
lemma contract_packet (σ : Perm N) (l r : N → D → K) :
    ∑ z : N → D × D, packet (spanWire K S Q D) σ z *
      (∏ n, l n (z n).1 * r n (z n).2) =
        ∏ n, ∑ d : D, l n d * r (σ n) d := by
  have h (n) :
      ∑ d : D, l n d * r (σ n) d =
        ∑ z : D × D, wire D K z * (l n z.1 * r (σ n) z.2) := by
    simp [Fintype.sum_prod_type, wire]
  simp_rw [h]
  rw [Fintype.prod_sum]
  let L := Layout.wire (page1 S Q) (page2 S Q) D
  apply Fintype.sum_equiv (pullEquiv L (action S σ))
  intro z
  -- The payloads agree exactly at the permuted coordinates.
  rw [Finset.prod_mul_distrib (f := fun n => wire D K _)]
  apply congrArg (_ * ·)
  have eq (n) : (pullEquiv L (action S σ)) z n = ((z n).1, (z (σ n)).2) := by
    apply Prod.ext
    · exact (pull_rel L (action S σ) z (page1 S Q) n).1 rfl
    · have := (pull_rel L (action S σ) z (page2 S Q) n).2 rfl
      rw [action_page2, ite_eq_right htip] at this
      exact this
  simp only [eq, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun n => r n (z n).2)]

/-- Suppose we can pick a permutation for each pair of words, so that on
each matched pair of lanes the wire contracts to the outer product of
the desired vectors (using fixed maps `l`, `r`). Then the twist by this
list maps to two copies of the controlled-vector tensor. -/
lemma match_cv {C : Type} [Finite C] [Finite X] [Nonempty ↥S]
    (v : I → X → K) (w : C → N → I) (π : C × C → Perm N)
    (l r : N → X → D → K)
    (h : ∀ c n x y,
      ∑ d : D, l n x d * r (π c n) y d = v (w c.1 n) x * v (w c.2 (π c n)) y) :
    (twist π (spanWire K S Q D)).Res (cv Q S (expand v w) ^ 2) := by
  let f (p : (N → D × D) × (N → X) × (N → X)) :=
    ∏ n, l n (p.2.1 n) (p.1 n).1 * r n (p.2.2 n) (p.1 n).2
  -- Payload coordinates are all at Q after placing.
  let M := Layout.atom Q (N → X)
  have hf : ((placed (spanWire K S Q D) N).prod (M.prod M)).At Q f := by
    intro p q e
    apply congrArg f
    refine Prod.ext (funext fun n => ?_) (Prod.ext (e.2.1 rfl) (e.2.2 rfl))
    exact Prod.ext ((e.1 _ fold_page1 n).1 rfl) ((e.1 _ fold_page2 n).2 rfl)
  rw [twist, pow_two, cv, ← tagObj_prod]
  refine tagObj_res _ _ _ hf.pure ?_
  rintro c ⟨x, y⟩
  symm
  refine (contract_packet htip (π c) (fun n => l n (x n)) (fun n => r n (y n))).trans ?_
  simp only [h, Finset.prod_mul_distrib, tmul_apply, expand, tpi_apply]
  rw [Equiv.prod_comp (π c) (fun n => v (w c.2 n) (y n))]

end Contract


/-- At each block both lists are permutations of I. Move from positions
to row numbers, change the block, then invert the right list. -/
def pairOrders {A : Type} (τ : I → Perm A) (l r : A → Perm I) : Perm (A × I) :=
  let middle : Perm (A × I) := (Equiv.prodComm ..).trans
    (((Equiv.refl I).prodShear τ).trans (Equiv.prodComm ..))
  ((Equiv.refl A).prodShear l).trans
    (middle.trans ((Equiv.refl A).prodShear (fun a => (r a).symm)))

lemma pairOrders_row {A : Type} (τ : I → Perm A) (l r : A → Perm I) (z : A × I) :
    r (pairOrders τ l r z).1 (pairOrders τ l r z).2 = l z.1 z.2 :=
  Equiv.apply_symm_apply (r (τ (l z.1 z.2) z.1)) _

/-- A copy of each matrix is used for every element of P. Partners
stay in that copy and their two matrices add to the row outer product. -/
lemma fixed_orders [Nonempty ↥S] [Fintype I] [Fintype X] (htip : Q ∉ S)
    (v : I → X → K) (H : AddSubgroup (X → X → K)) [Fintype H]
    (P : Type) [Fintype P] (cover : ∀ i, (fun x y => v i x * v i y) ∈ H) :
    ∃ π : ((H × P) → Perm I) × ((H × P) → Perm I) → Perm ((H × P) × I),
      (twist π (spanWire K S Q (X ⊕ X))).Res
        ((cv Q S (expand v (fun y : Perm I => (y : I → I))) ^ Fintype.card (H × P)) ^ 2) := by
  let τ (i : I) : Perm (H × P) :=
    (Equiv.subLeft (⟨_,cover i⟩ : H)).prodCongr (Equiv.refl P)
  let π (p : ((H × P) → Perm I) × ((H × P) → Perm I)) := pairOrders τ p.1 p.2
  refine ⟨π, ?_⟩
  rw [← cv_blocks]
  let δ (x y : X) := if x = y then (1 : K) else 0
  let l (a : H) (x : X) := Sum.elim (δ x) (a.val x)
  let r (b : H) (y : X) := Sum.elim (fun x => b.val x y) (δ y)
  have contract (a b : H) (x y : X) :
      ∑ d, l a x d * r b y d = b.val x y + a.val x y := by
    simp [Fintype.sum_sum_type, l, r, δ]
  refine match_cv htip _ _ _ (fun z => l z.1.1) (fun z => r z.1.1) ?_
  intro z u x y
  simp only [contract,blocksList]
  rw [show z.2 (π z u).1 (π z u).2 = z.1 u.1 u.2 from pairOrders_row τ z.1 z.2 u]
  change v (z.1 u.1 u.2) x * v (z.1 u.1 u.2) y - u.1.1.val x y + u.1.1.val x y = _
  rw [sub_add_cancel]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist
