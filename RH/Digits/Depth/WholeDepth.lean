import RH.Digits.Depth.WholeDepthRaw
import RH.Digits.Increments.WholeEndpointBase

/-! The output mask is positive only above slope -g. The same estimate
for the selected parity minus the permuted bit gives both endpoints
of the price comparison. -/
namespace UniformDigits.Whole

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinaryDepth BinarySquare BinaryConvex BinaryProfile BinarySquare.Profile
open BinaryCompute (Params)
open Weight.Table (Raw rawTerms rawZero)
noncomputable section
set_option maxRecDepth 4000

private theorem cover_base {p : Profile} {K : ℝ} (M : BinarySquare.Mask p K) {P : Point} (h : p.good P) :
    p.base P ≤ 2*M.input (half P) := by
  have r := pair_range (good_pair h)
  have a : p.ψ (P.1/2) ≤ 5 := (p.upper _ r.1 r.2).trans (by linarith [r.2])
  have q : 5 ≤ padding K (half P) := by
    have lo : p.η/8 ≤ max 0 (min (P.1/2-1) (2-P.1/2)) :=
      le_max_of_le_right (le_min (by linarith only [h.1,p.eta]) (by linarith only [h.2,p.eta]))
    exact le_trans (by linarith only [M.height] : 5 ≤ K*(p.η/8))
      (mul_le_mul_of_nonneg_left lo M.pos.le)
  exact mul_le_mul_of_nonneg_left
    (le_max_of_le_right (le_min le_rfl (a.trans q))) (by norm_num)

/-- Where the output has positive depth, the slope cannot be in a left cell. -/
private theorem activated (B : ℕ) (hb : 16 ≤ B) (N : ℕ) (hn : (B:ℝ)^200 ≤ N) {P : Plane} (h : 0 < clipped N (wave B hb) P) :
   0 < (atBase B hb).output (point P) ∧ -(1/(B:ℝ)^200)*P 0 ≤ P 1 := by
  rw [clipped_apply,wave_apply] at h
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  have c := (lt_max_iff.mp b).resolve_right (lt_irrefl _)
  have hp := (pair_range (good_pair (output_pos a).1)).1
  refine ⟨a,?_⟩
  have p := pow_pos (base_pos B hb) 200
  rw [neg_mul,div_mul_eq_mul_div,one_mul,←neg_div,div_le_iff₀ p]
  rcases le_total (P 1) 0 with h'|h'
  · linarith only [c, mul_le_mul_of_nonpos_right hn h']
  · linarith only [hp,mul_nonneg h' p.le]

variable {E : Type} [Nonempty E] {V : View Plane E} {n : ℕ} {v : Params} {s : Fans v n V}

/-- The first endpoint needs no new record. At the second we add only
the mask on the same selected parity, keeping the input split fixed. -/
theorem selected_reads (N : ℕ) (t : Tables s) (hn : (v.B:ℝ)^200 ≤ N) :
    Certificates V s.Y t.selected (permuted s.π s.Y)
      (xProfile v.B v.precision_min) (clipped N (wave v.B v.precision_min))
      (paidDepth v.B v.precision_min) (gamma v.B) (plus v.B v.precision_min) := by
  let p := atBase v.B v.precision_min
  let w := clipped N (wave v.B v.precision_min)
  let z := plus v.B v.precision_min
  have hg := gamma_pos v.B v.precision_min
  have hz : gamma v.B ≤ z :=
    le_mul_of_one_le_right hg.le (le_add_of_nonneg_right (sigma_nonneg _ _))
  have diff (i : Fin n) : s.model.Has (t.scheme.selected i - t.scheme.b i) (z • w : PL) := by
    refine s.model.mono (t.scheme.difference i).nonneg ?_
    intro P
    rw [PL.smul_apply]
    rcases le_or_gt (w P) 0 with lo|hi
    · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos (hg.le.trans hz) lo)
    obtain ⟨hp,hr⟩ := activated v.B v.precision_min N hn hi
    have inside : p.good (point P) ∧ -t.scheme.G.g*(point P).1 ≤ (point P).2 :=
      ⟨(output_pos hp).1,hr⟩
    apply le_max_of_le_left
    rw [scaled,onRegion,ite_eq_left inside]
    refine (mul_le_mul_of_nonneg_left (clipped_le N _ P) (hg.le.trans hz)).trans ?_
    unfold z
    rw [wave_apply,plus,mul_assoc]
    exact mul_le_mul_of_nonneg_left (output_strict (sigma_nonneg _ _) hp) hg.le
  constructor
  · intro i
    have base : s.model.Has (t.scheme.b i) (gamma v.B • w : PL) := by
      refine s.model.mono (s.source.baseline i) ?_
      intro P
      rw [PL.smul_apply,scaled]
      refine mul_le_mul_of_nonneg_left ((clipped_le N _ P).trans ?_) hg.le
      rw [wave_apply]
      rcases le_or_gt (p.output (point P)) 0 with lo|hi
      · exact lo.trans (mul_nonneg (by norm_num) (le_max_left ..))
      exact (output_pos hi).2.trans (cover_base (mask _ _) (output_pos hi).1)
    have small := (diff i).nonneg.mono (g:=⇑(gamma v.B • w : PL)) (by
      intro P
      rw [PL.smul_apply,PL.smul_apply]
      rcases le_total (w P) 0 with lo|hi
      · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos hg.le lo)
      exact le_max_of_le_left (mul_le_mul_of_nonneg_right hz hi))
    have read := small.add_same base
    rw [sub_add_cancel,t.selected_eq] at read
    exact read
  · intro i
    let Y := s.batch ∪ singleBand t.selected (z • w : PL)
    let D := paperDepth V Y
    have extra := paperDepth.request_band (X:=Y) V t.selected
      (show singleBand t.selected (z • w : PL) ⊆ Y from Set.subset_union_right) i
    have same : D.Has (t.scheme.selected i - t.scheme.b i) (z • w : PL) :=
      (diff i).elim fun k a => ⟨k, BinaryDepth.replay (X:=s.batch) Set.subset_union_left a⟩
    rw [t.selected_eq] at same
    have improved := extra.sub_same same
    erw [sub_sub_cancel] at improved
    have ordinary := BinaryDepth.keep (V := V) (X := s.batch) (Y := Y) Set.subset_union_left
      ((s.source.build t.left t.right).b i) _ (s.source.baseline i)
    have both := ordinary.sup improved
    erw [s.target t.left t.right i] at both
    refine D.mono both ?_
    intro P
    refine (paidDepth_le v.B v.precision_min P).trans ?_
    rw [mul_max_of_nonneg _ _ hg.le,PL.smul_apply]
    refine max_le_max le_rfl ?_
    unfold w z
    rw [onRegion]
    split
    · rename_i inside
      rw [clipped_upper N (wave_bound v.B v.precision_min) inside.2.1,wave_apply]
      exact (mul_le_mul_of_nonneg_left (added_boost (sigma_nonneg _ _) inside) hg.le).trans_eq
        (by rw [plus,added,mul_assoc])
    rw [mul_zero]
    refine mul_nonneg (hg.le.trans hz) ?_
    rw [clipped_apply,wave_apply]
    exact le_min (le_max_left ..) (le_max_right ..)

/-- Every input packet and every selected pair is present before any
lower digit is used. Only the endpoint height has to cover the gap. -/
theorem raw_more_cert (v : Params) (n N : ℕ) (hn : (v.B:ℝ)^200 ≤ N) :
    @Certificates (Raw v n) n ⟨rawZero v n⟩ (Weight.Table.rawMore v n)
      (fun e => e.1.Y) (BinaryPrice.bit (rawTerms v n).o) (fun e => e.1.b)
      (xProfile v.B v.precision_min) (clipped N (wave v.B v.precision_min))
      (paidDepth v.B v.precision_min) (gamma v.B) (plus v.B v.precision_min) := by
  let _ : Nonempty (Raw v n) := ⟨rawZero v n⟩
  have h : Weight.Table.rawView v n ≤ Weight.Table.rawMore v n := fun _ _ _ a => ⟨a.1.1,a.2⟩
  obtain ⟨t,he⟩ := RawDepth.tables h
  have a := selected_reads N t hn
  rw [he] at a
  exact a

end
end UniformDigits.Whole
