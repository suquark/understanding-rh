import RH.Analysis.Translations.BinaryMixCells

/-! Use all the cell endpoints, before selecting any shifts. A log dilation
and its first mark to the right give identical counts for every cell. -/
noncomputable section
open Finset Real
namespace Disk.Binary.Mix

private lemma marks_room (J t : ℕ) (hb : 2 < b t) :
    C J t * (2*t * ((primes J t).card * 2)) + 2 ≤ U J t ^ 3 := by
  have hu2 : 2 ≤ U J t ^ 2 := by
    have u : 2 ≤ U J t := by
      unfold U
      have := X_pos J t
      exact le_trans (show 2 ≤ b t^2 by nlinarith) (Nat.le_mul_of_pos_left _ this)
    nlinarith
  have cb : C J t = U J t * b t ^ 2 := by unfold C U; ring
  have h5 : 4 * b t ^ 3 + 1 ≤ U J t := calc
    _ ≤ b t ^ 2 * b t ^ 3 := by
      have h3 : 1 ≤ b t ^ 3 := Nat.one_le_pow 3 _ (b_pos _)
      nlinarith only [h3,Nat.mul_le_mul_right (b t ^ 3) (show 5 ≤ b t ^ 2 by nlinarith)]
    _ ≤ U J t := by
      rw [← pow_add, U, X, mul_assoc, ← pow_add]
      exact (Nat.pow_le_pow_right (b_pos _) (by decide : 2+3 ≤ 100+2)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos (m_pos ..) _))
  have ht : t ≤ b t := Nat.lt_two_pow_self.le
  calc
    _ ≤ C J t * (2*b t * (U J t * 2)) + U J t ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_right _ (card_bound ..)))) hu2
    _ = (4 * b t ^ 3 + 1) * U J t ^ 2 := by rw [cb]; ring
    _ ≤ U J t * U J t ^ 2 := Nat.mul_le_mul_right _ h5
    _ = U J t ^ 3 := by ring

/-- Clip the full list to the prescribed window and include both endpoints. -/
theorem all_marks {J t : ℕ} (hb : 2 < b t) :
    ∃ E : Finset ℝ, E.card ≤ U J t ^ 3 ∧
      (∀ s ∈ E, s ≤ log (b t)) ∧
      ∀ u : ℝ, u ∈ Set.Icc (-log (b t)) (log (b t)) → ∃ s ∈ E,
        ∀ (i : Fin (C J t)) (j : Shifts t), cell J t i j.val u = cell J t i j.val s := by
  classical
  let L := Fin (C J t) × Shifts t × ↥(primes J t) × Bool
  let mark (v : L) := min (log (b t))
    ((if v.2.2.2 then left J t v.1 v.2.1 else right J t v.1 v.2.1) -
      (log v.2.2.1.val.val - T J t))
  let E := insert (log (b t)) (univ.image mark)
  have last : log (b t) ∈ E := mem_insert_self ..
  have ub (s : ℝ) (hs : s ∈ E) : s ≤ log (b t) := by
    rcases mem_insert.mp hs with rfl|h
    · exact le_rfl
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact min_le_left ..
  let F := insert (-log (b t)) (E.filter (-log (b t) ≤ ·))
  have hi : -log (b t) ≤ log (b t) := neg_le_self (log_nonneg (by exact_mod_cast b_pos t))
  have up (s : ℝ) (h : s ∈ F) : s ≤ log (b t) := by
    rcases mem_insert.mp h with e|f
    · exact e.le.trans hi
    · exact ub s (mem_filter.mp f).1
  refine ⟨F,?_,up,?_⟩
  · have bound : F.card ≤ Fintype.card L + 2 := calc
      _ ≤ (E.filter (-log (b t) ≤ ·)).card + 1 := card_insert_le ..
      _ ≤ E.card + 1 := Nat.add_le_add_right (card_filter_le ..) _
      _ ≤ ((univ.image mark).card + 1) + 1 := Nat.add_le_add_right (card_insert_le ..) _
      _ ≤ _ := by simpa using Nat.add_le_add_right (card_image_le (f:=mark) (s:=univ)) 2
    apply bound.trans
    have n : Fintype.card (Shifts t) = 2*t := by
      unfold Shifts
      rw [Fintype.card_coe,Int.card_Ico]
      omega
    simpa only [L,card_univ,Fintype.card_prod,Fintype.card_fin,n,
      Fintype.card_coe,Fintype.card_bool] using marks_room J t hb
  intro u hu
  obtain ⟨s,hs,least⟩ := exists_min_image (E.filter (u ≤ ·)) id
    ⟨_,mem_filter.mpr ⟨last,hu.2⟩⟩
  obtain ⟨mem,us⟩ := mem_filter.mp hs
  have same (y : ℝ) (h : min (log (b t)) y ∈ E) : u ≤ y ↔ s ≤ y :=
    ⟨fun uy => (least _ (mem_filter.mpr ⟨h,le_min hu.2 uy⟩)).trans (min_le_right ..),us.trans⟩
  refine ⟨s,mem_insert_of_mem (mem_filter.mpr ⟨mem,hu.1.trans us⟩),fun i j => sum_congr rfl fun p hp => ?_⟩
  have l := same (left J t i j - (log p.val - T J t))
    (mem_insert_of_mem (mem_image.mpr ⟨(i,j,⟨p,hp⟩,true), mem_univ _, rfl⟩))
  have r := same (right J t i j - (log p.val - T J t))
    (mem_insert_of_mem (mem_image.mpr ⟨(i,j,⟨p,hp⟩,false), mem_univ _, rfl⟩))
  simp only [le_sub_iff_add_le'] at l r
  have l' := not_congr l
  simp only [not_le] at l'
  exact if_congr (and_congr l' r) rfl rfl

end Disk.Binary.Mix
