module
public import RH.Geometry.Integration.Budget
@[expose] public noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace ArcCost

theorem circle.turn {f : ℝ → ℝ} {v : ℝ} (u : circle f v) :
    circle (fun x => if x ≤ π then f (x+π) else f (x-π)) v := by
  obtain ⟨P,E,hp,d,h⟩ := u
  let Q (x : ℝ) := if x ≤ π then P (x+π) else P (x-π)+2*v
  refine ⟨Q,insert π ((E.image (· - π)) ∪ E.image (· + π)),?_,?_,?_⟩
  · have i : ContinuousOn (fun x => P (x+π)) (Icc 0 π) :=
      hp.comp (by fun_prop : ContinuousOn (fun x => x+π) _) fun x hx =>
        ⟨by linarith [hx.1,pi_pos],by linarith [hx.2]⟩
    have j : ContinuousOn (fun x => P (x-π)+2*v) (Icc π (2*π)) :=
      (hp.comp (by fun_prop : ContinuousOn (fun x => x-π) _) (fun x hx =>
        ⟨by linarith [hx.1],by linarith [hx.2,pi_pos]⟩)).add continuousOn_const
    rw [← Icc_union_Icc_eq_Icc pi_pos.le (by linarith [pi_pos] : π ≤ 2*π)]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact i.congr (fun _ hx => ite_eq_left hx.2)
    · apply j.congr
      intro x hx
      unfold Q
      split
      next l =>
        have e := l.antisymm hx.1
        simp only [e,← two_mul,sub_self]
        linarith only [h]
      next => rfl
  · intro x i n
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at n
    rcases lt_or_gt_of_ne n.1 with l|l
    · simp only [ite_eq_left l.le]
      have hd := d (x+π) ⟨by linarith [pi_pos,i.1],by linarith⟩
        (fun hx => n.2.1 (Finset.mem_image.mpr ⟨_,hx,add_sub_cancel_right ..⟩))
      have b := hd.scomp x ((hasDerivAt_id' x).add_const π)
      simp only [smul_eq_mul,one_mul] at b
      apply b.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds l] with z hz
      simp [Q,le_of_lt hz]
    · simp only [ite_eq_right l.not_ge]
      have hd := d (x-π) ⟨by linarith,by linarith [pi_pos,i.2]⟩
        (fun hx => n.2.2 (Finset.mem_image.mpr ⟨_,hx,sub_add_cancel ..⟩))
      have b := (hd.scomp x ((hasDerivAt_id' x).sub_const π)).add_const (2*v)
      simp only [smul_eq_mul,one_mul] at b
      apply b.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds l] with z hz
      simp [Q,hz.not_ge]
  · simp only [Q,ite_eq_left pi_pos.le,ite_eq_right (by linarith [pi_pos] : ¬2*π ≤ π),
      zero_add,show 2*π-π = π by ring,add_sub_cancel_left]
end ArcCost
