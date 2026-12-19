module
public import RH.Prices.Interpolate.Normalize
public import RH.Prices.Supply.Demand

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter ShortFit
open Book Schedule Diagonal Crossing Square
open scoped Classical Pointwise
noncomputable section

namespace Unfixed
variable {K I : Type} [Field K] {F : Filter (Obj K I → ℝ)}

def distTable (p : Obj K I → ℝ) (i j : I) := p (Raw.edge K i j (Fin 2)).obj

lemma pseudo [Fintype I] (law : Sheet F id) :
    ∀ᶠ p in F, IsPseudo (distTable p) := by
  have self (u : I) : ∀ᶠ p in F, distTable p u u = 0 := by
    have h : (Layout.wire u u (Fin 2)).At u (wire (Fin 2) K) :=
      fun _ _ e => congrArg _ (Prod.ext (e.1 rfl) (e.2 rfl))
    filter_upwards [law.res (Obj.Res.pure (x:=1) (r:=Raw.edge K u u (Fin 2))
      one_ne_zero h.pure),law.one,law.nonneg (Raw.edge K u u (Fin 2)).obj] with p a b c
    exact le_antisymm (a.trans_eq b) c
  have tri (u v z : I) : ∀ᶠ p in F,
      distTable p u z ≤ distTable p u v + distTable p v z := by
    let c (i : Bool) : Fin 2 × Fin 2 → Fin 2 := if i then Prod.fst else Prod.snd
    let send (x : I) (i : Bool) := if i then x else z
    have atSite (x : I) (i) : (Layout.wire x z (Fin 2)).At (send x i) (c i) := by
      cases i
      · exact fun _ _ h => h.2 rfl
      · exact fun _ _ h => h.1 rfl
    have tr := relay (wire (Fin 2) K) (Layout.wire v z (Fin 2)) (Layout.wire u z (Fin 2))
      c (send u) (send v) (atSite v) (atSite u) (fun _ _ e => Prod.ext (e true) (e false))
    rw [Fintype.prod_bool] at tr
    have a := Raw.edge_ne K u v (Fin 2)
    have b := Raw.edge_ne K z z (Fin 2)
    filter_upwards [law.res tr,law.mul a b,law.mul (Raw.edge_ne K v z (Fin 2))
      (mul_ne_zero a b),self z] with p e f g s
    have t := e.trans_eq (g.trans (congrArg (_ + ·) f))
    change distTable p u z ≤ distTable p v z + (distTable p u v + distTable p z z) at t
    rwa [s,add_zero,add_comm] at t
  filter_upwards [eventually_all.mpr self,
    eventually_all.mpr fun u => eventually_all.mpr fun v => eventually_all.mpr (tri u v)] with p a b
  exact ⟨a,fun i j => by rw [distTable,distTable,Raw.edge_symm],b⟩

variable {D R : ℕ}
local notation "S" => Fin 4

def separated (D : ℕ) (d : Distance S) :=
  (∀ i j, d i j ≤ 1) ∧
  max (d 0 1 + d 2 3) (d 0 3 + d 2 1) + 1/(D:ℝ) ≤ d 0 2 + d 1 3

/-- The non-tree gap holds simultaneously with any requested
finite comparisons. No edge is required to have a prescribed limit. -/
theorem four (K : Type) [Field K] [CharZero K]
    (hD : 0 < D) (fail : Square.Failures D R) :
    ∃ G : Filter (Obj K S → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ p in G, p (coin K S) = 1 ∧ IsPseudo (distTable p) ∧ separated D (distTable p) := by
  let V : Menu K S := ⟨stock K,(Set.finite_singleton _).insert _,Square.live⟩
  have pairNe (a b c d : S) : (pair K a b c d 1).obj ≠ 0 :=
    mul_ne_zero (Raw.edge_ne _ _ _ _) (Raw.edge_ne _ _ _ _)
  have bad : ¬Bought V D ((cross K 1).obj ^ D) := by
    rintro ⟨k,span⟩
    rw [← pow_mul] at span
    exact forbidden (K:=K) (k:=k) hD fail span
  obtain ⟨G,live,h,upper⟩ := normalized (pow_ne_zero D (pairNe 0 2 1 3)) V D bad
  have val (a b c d : S) : ∀ᶠ p in G, p (pair K a b c d 1).obj =
      distTable p a b + distTable p c d :=
    h.mul (Raw.edge_ne K a b (Fin 2)) (Raw.edge_ne K c d (Fin 2))
  have cap (i j : S) : ∀ᶠ p in G, distTable p i j ≤ p (coin K S) := by
    apply h.res
    rw [coin,Raw.edge_label]
    apply Raw.label_drop
    exact fun a _ => ⟨a,rfl⟩
  refine ⟨G,live,h,?_⟩
  filter_upwards [upper,pseudo h,eventually_all.mpr fun i => eventually_all.mpr (cap i),
    val 0 2 1 3,val 0 1 2 3,val 0 3 2 1,h.pow (cross K 1).obj D] with p a b c u v w t
  refine ⟨a.1,b,fun i j => (c i j).trans_eq a.1,?_⟩
  have total : (D:ℝ)*max (distTable p 0 1 + distTable p 2 3)
      (distTable p 0 3 + distTable p 2 1) + 1 ≤ (D:ℝ)*(distTable p 0 2 + distTable p 1 3) := by
    rw [← u,← v,← w,mul_max_of_nonneg _ _ (Nat.cast_nonneg D),← max_add_add_right]
    apply max_le
    · exact (a.2 _ (.inl rfl) (pairNe 0 1 2 3)).trans_eq t
    · exact (a.2 _ (.inr rfl) (pairNe 0 3 2 1)).trans_eq t
  have pos : (0:ℝ) < D := by exact_mod_cast hD
  apply (mul_le_mul_iff_right₀ pos).mp
  rwa [mul_add,mul_one_div_cancel pos.ne']

end Unfixed
