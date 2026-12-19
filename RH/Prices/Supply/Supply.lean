module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Projection

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K I : Type} [Field K] [Fintype I] {D R : ℕ}


/-- The caller may ask for its own rational positions and any finite
numbered set of products and justified comparisons. No full price on
the requested sites is part of this interface. -/
def Seed (B : Kit K) := ∀ {I : Type} [Fintype I] [Nonempty I] (u : I → Site)
    (ε : ℚ), 0 < ε → Printable B u ε

end Certified.Kit

namespace Certified.Kit
variable {K I : Type} [Field K] [Fintype I] [Countable K]

open OneTarget.Survey

/-- The table achieving a lower bound can be reused for nearby placements. -/
structure Room (a : LowerTest K I) (X : I → Plane) : Prop where
  metric : ∀ i j, |dist (position (a.u i)) (position (a.u j)) - dist (X i) (X j)| ≤ (a.δ:ℝ)/2
  budget : ∀ r : Raw K I, r.obj ∣ a.T →
    (∑ i, dist (position (a.u i)) (X i)) * bits r.X ≤ 1/64

omit [Countable K] [Fintype I] in
private lemma part_bits (s r : Raw K I) (hn : s.obj ≠ 0) (h : r.obj ∣ s.obj) :
    bits r.X ≤ bits s.X := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨v,rfl⟩ := y.exists_rep
  have live : r.obj * v.obj ≠ 0 := hy ▸ hn
  obtain ⟨i,_⟩ := r.exists_ne (left_ne_zero_of_mul live)
  obtain ⟨j,_⟩ := v.exists_ne (right_ne_zero_of_mul live)
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty v.X := ⟨j⟩
  obtain ⟨f,_,_⟩ := Raw.iso_of (r:=s) (s:=r.prod v) (by rwa [Raw.prod_obj])
    hn
  rw [bits_congr f]
  change bits r.X ≤ bits (r.X × v.X)
  rw [bits_prod]
  exact le_add_of_nonneg_right (bits_nonneg _)

lemma shift_dist {X X' Y Y' : Plane} {e : ℝ} (a : dist X X' < e) (b : dist Y Y' < e) :
    |dist X Y - dist X' Y'| ≤ e+e := by
  have u := (abs_dist_sub_le _ _ Y).trans_lt a
  have v := (abs_dist_sub_le _ _ X').trans_lt b
  rw [dist_comm Y,dist_comm Y'] at v
  apply abs_le.mpr
  constructor <;> linarith only [abs_lt.mp u,abs_lt.mp v]

/-- A single finite size and two strict rational radii suffice for every
factor. When X is rational, squaring checks each radius without a logarithm. -/
def Sized (a : LowerTest K I) (X : I → Plane) :=
  ∃ w : Raw K I, w.obj = a.T ∧
    ∀ i, dist (X i) (position (a.u i)) <
      min ((a.δ:ℝ)/4) ((1/64)/(Fintype.card I * (Ticket.widthBits (Nat.card w.X):ℝ) + 1))

omit [Countable K] in
lemma Sized.room {a : LowerTest K I} {X : I → Plane} (h : Sized a X) : Room a X := by
  obtain ⟨w,eq,close⟩ := h
  let n : ℝ := Ticket.widthBits (Nat.card w.X)
  let γ := (1/64)/(Fintype.card I * n + 1)
  have small i := (close i).trans_le (min_le_left _ _)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have gp : 0 < γ := by unfold γ; positivity
  constructor
  · intro i j
    rw [abs_sub_comm]
    exact (shift_dist (small i) (small j)).trans (by linarith)
  intro r hr
  have b : bits r.X ≤ n := (part_bits w r (eq.symm ▸ a.nz) (eq.symm ▸ hr)).trans
    (Ticket.bits_bound _)
  have sum : (∑ i,dist (position (a.u i)) (X i)) ≤ Fintype.card I * γ := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show dist (position (a.u i)) (X i) ≤ γ from (dist_comm _ _).trans_le
        ((close i).trans_le (min_le_right _ _)).le)
  refine (mul_le_mul sum b (bits_nonneg _) (by positivity)).trans ?_
  have endpt : γ * (Fintype.card I * n + 1) = 1/64 :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [endpt,gp]

end Certified.Kit
