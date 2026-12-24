module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Defs

/-! Planar widths of finite sets, pairs and triangles. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open ArcCost Filter Topology
open scoped RealInnerProductSpace Classical

namespace Cap

variable {s : Finset Plane}

lemma support_one (x g : Plane) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins (hs : s.Nonempty) (x g : Plane) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : Plane} (hx : x ∈ s) (g : Plane) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

lemma planar (s : Finset Plane) : Has (support s) (width s) := by
  have h : Pieces (support s) := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
        using Pieces.const 0
    induction hs using Finset.Nonempty.cons_induction with
    | singleton x =>
      rw [funext (support_one x)]; exact Pieces.line _
    | cons x s h hs ih =>
      rw [Finset.cons_eq_insert, funext (ins hs x)]
      exact (Pieces.line _).sup ih
  exact h.admits.has

@[simp] lemma empty_width : width ∅ = 0 := by
  apply (planar _).unique
  rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
  exact Has.zero

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c : Plane) :
    width {a, b, c} = perim3 a b c := by
  let S : Finset Plane := {a,b,c}
  have eq (g : Plane) : support S g + support S (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [S, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have absProj (v : Plane) : Has (fun x => |⟪v,x⟫|) (2*‖v‖) := by
    have h := (unit_projection v).add (unit_projection (-v))
    have i (x : ℝ) : max x 0 + max (-x) 0 = |x| := by rw [abs_eq_max_neg];grind
    simpa only [norm_neg,inner_neg_left,i,two_mul] using h
  have h := (((absProj (a-b)).add (absProj (b-c))).add (absProj (c-a))).scale (1/2)
  have e := (planar S).add (planar S).antipode
  simp_rw [eq,div_eq_inv_mul] at e
  simp only [one_div] at h
  have k := e.unique h
  change width S = _
  rw [perim3,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith only [k]

lemma width_pair (a b : Plane) : width {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b

end Cap

end OAI.NumberTheory.Transcendence.Tensor.Flat
