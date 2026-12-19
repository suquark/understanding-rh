module
public import RH.Coefficients.Exchange.SimpleMask
import RH.Coefficients.Masks.Approx

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open OAI.NumberTheory.Transcendence.Tensor
open Pressure.Exchange.SimpleMask

/-- Each row of s or t gives exactly one clause. Choosing the distinguished
row requires only comparing rational lower endpoints at the origin. -/
public lemma split_rows {f g h : PL} (s t : Rows) (hs : s.Holds f) (ht : t.Holds g)
    {b δ : ℝ} (hδ : 0 < δ) (hgap : ∀ P, b + δ ≤ (f ⊔ g) P + h (-P)) :
    ∃ (M : Mask) (e : Option M.Y ≃ s.I ⊕ t.I),
      (∀ P, M.profile P ≤ h P - δ / 4) ∧
      ∀ c P, b + δ / 2 ≤ (Sum.elim (fun _ => f) (fun _ => g) (e c)) P + M.clause c (-P) := by
  classical
  let a := s.join t
  let H : s.I ⊕ t.I → PL := Sum.elim (fun _ => f) (fun _ => g)
  have ok : a.Holds (f ⊔ g) := by
    intro P z
    rw [PL.sup_apply,le_max_iff,hs,ht]
    constructor
    · rintro (⟨i,w⟩|⟨i,w⟩)
      · exact ⟨.inl i,w⟩
      · exact ⟨.inr i,w⟩
    · rintro ⟨i,w⟩
      cases i with
      | inl i => exact .inl ⟨i,w⟩
      | inr i => exact .inr ⟨i,w⟩
  have oneLow (i : a.I) (P : Plane) : ∃ j, a.line i j P ≤ H i P := by
    obtain ⟨v,_,hv⟩ := Finset.univ.exists_min_image (fun j => a.line i j P) Finset.univ_nonempty
    have h (j : a.J i) := hv j (Finset.mem_univ _)
    refine ⟨v, ?_⟩
    cases i with
    | inl i => exact (hs P _).mpr ⟨i,h⟩
    | inr i => exact (ht P _).mpr ⟨i,h⟩
  obtain ⟨pivot, key, low, near⟩ := a.lower (by linarith : 0 < δ/8)
  obtain ⟨o,_,ho⟩ := Finset.univ.exists_max_image key Finset.univ_nonempty
  let Y := {j : a.I // j ≠ o}
  let flip (u : Pair) (r : ℝ) : Pair := ⟨u.site, r-u.b⟩
  have eval (u : Pair) (r : ℝ) (P : Plane) : flip u r P = r-u (-P) := by
    simp only [flip,Pair.apply_def,inner_neg_right]
    ring
  let tap (i : a.I) (j : a.J i) := flip (a.line i j) (b+δ/2)
  let row (i : a.I) := flip (a.line i (pivot i)) (b+3*δ/4)
  have sep {i k : a.I} (h : key i ≤ key k) (j : a.J k) : (tap k j).b < (row i).b := by
    have hh := Rat.cast_le (K := ℝ) |>.mpr h
    simp only [row,tap,flip]
    linarith only [hh,low k j,near i,hδ]
  let M : Mask := {
    Y := Y
    I := a.J o
    J := fun y => a.J y.val
    head := tap o
    side := fun y => tap y.val
    row := fun y => row y.val
    head_lt := fun u y => sep (ho y.val (Finset.mem_univ _)) u
    side_lt := fun y u => sep le_rfl u
  }
  let e := Equiv.optionSubtypeNe o
  have inc (c : Option M.Y) (u : a.J (e c)) : (tap (e c) u).pl ≤ M.clause c := by
    cases c with
    | none => exact M.head_le u
    | some y => exact M.side_le y u
  refine ⟨M,e,fun P => ?_,fun c P => ?_⟩
  · obtain ⟨i,w⟩ := (ok (-P) _).mp le_rfl
    specialize hgap (-P)
    rw [neg_neg] at hgap
    have le (j : a.J i) : tap i j P ≤ h P - δ/4 := by
      unfold tap
      rw [eval]
      linarith only [hgap,w j,hδ]
    by_cases eq : i = o
    · apply (M.profile_le_head P).trans
      have : Nonempty M.I := M.nonemptyI
      rw [Mask.headProfile,PL.finSup_apply]
      apply finSup_le
      change ∀ j : a.J o, tap o j P ≤ _
      rw [← eq]
      exact le
    · let y : Y := ⟨i,eq⟩
      apply (M.profile_le_side y P).trans
      rw [Mask.sideProfile,PL.finSup_apply]
      apply finSup_le
      rintro (_ | u)
      · change flip (a.line i (pivot i)) (b+3*δ/4) P ≤ _
        rw [eval]
        linarith only [hgap, w (pivot i)]
      · exact le u
  · obtain ⟨j,hj⟩ := oneLow (e c) P
    refine le_trans ?_ (add_le_add le_rfl (inc c j (-P)))
    change _ ≤ H (e c) P + flip (a.line (e c) j) (b+δ/2) (-P)
    rw [eval,neg_neg]
    linarith only [hj]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
