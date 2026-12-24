import RH.Primes.Tests.BinaryEndPieces

/-! Exact rational marks and the open-left gaps between successive marks. -/

open Finset
namespace Disk.Binary

theorem mem_gaps {E : Finset ℚ} {d : ℚ × ℚ} :
    d ∈ gaps E ↔ d.1 ∈ E ∧ d.2 ∈ E ∧ d.1 < d.2 ∧
      ∀ y ∈ E, y ≤ d.1 ∨ d.2 ≤ y := by
  rw [gaps,mem_biUnion]
  constructor
  · rintro ⟨x,hx,hd⟩
    split at hd
    · rename_i ne
      obtain rfl := mem_singleton.mp hd
      obtain ⟨r,l⟩ := mem_filter.mp (min'_mem _ ne)
      refine ⟨hx,r,l,fun y hy => ?_⟩
      rcases le_or_gt y x with h|h
      · exact Or.inl h
      · exact Or.inr (min'_le _ _ (mem_filter.mpr ⟨hy,h⟩))
    · simp at hd
  · rintro ⟨hx,hy,lt,apart⟩
    have h : d.2 ∈ E.filter (d.1 < ·) := mem_filter.mpr ⟨hy,lt⟩
    have ne : (E.filter (d.1 < ·)).Nonempty := ⟨_,h⟩
    refine ⟨d.1,hx,?_⟩
    rw [dite_eq_left ne,mem_singleton]
    obtain ⟨mem,gt⟩ := mem_filter.mp (min'_mem _ ne)
    exact Prod.ext rfl (le_antisymm ((apart _ mem).resolve_left gt.not_ge) (min'_le _ _ h))

theorem gaps_sep {E : Finset ℚ} {d g : ℚ × ℚ} (hd : d ∈ gaps E) (hg : g ∈ gaps E)
    (hne : d ≠ g) : d.2 ≤ g.1 ∨ g.2 ≤ d.1 := by
  obtain ⟨ld,rd,lt,sd⟩ := mem_gaps.mp hd
  obtain ⟨lg,rg,gt,sg⟩ := mem_gaps.mp hg
  rcases lt_trichotomy d.1 g.1 with l|eq|r
  · exact Or.inl ((sd _ lg).resolve_left l.not_ge)
  · have u := (sd _ rg).resolve_left (eq.trans_lt gt).not_ge
    have v := (sg _ rd).resolve_left (eq.symm.trans_lt lt).not_ge
    exact (hne (Prod.ext eq (u.antisymm v))).elim
  · exact Or.inr ((sg _ ld).resolve_left r.not_ge)

theorem gaps_card (E : Finset ℚ) : (gaps E).card ≤ E.card := by
  unfold gaps
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => (1:ℕ)) ?_).trans (by simp)
  intro x _
  split <;> simp

/-- If x is marked, assign it to the gap immediately to its left. -/
theorem gaps_cover {l r : ℚ} {E : Finset ℚ} {x : ℝ}
    (hl : l ∈ E) (hr : r ∈ E) (hxl : (l:ℝ) < x) (hxr : x ≤ r) :
    ∃ d ∈ gaps E, l ≤ d.1 ∧ d.2 ≤ r ∧ (d.1:ℝ) < x ∧ x ≤ d.2 := by
  classical
  obtain ⟨a,ha,ma⟩ := exists_max_image (E.filter fun a : ℚ => (a:ℝ) < x) id
    ⟨l,mem_filter.mpr ⟨hl,hxl⟩⟩
  obtain ⟨b,hb,mb⟩ := exists_min_image (E.filter fun b : ℚ => x ≤ (b:ℝ)) id
    ⟨r,mem_filter.mpr ⟨hr,hxr⟩⟩
  obtain ⟨aE,ax⟩ := mem_filter.mp ha
  obtain ⟨bE,xb⟩ := mem_filter.mp hb
  refine ⟨(a,b),mem_gaps.mpr ⟨aE,bE,?_,?_⟩,ma _ (mem_filter.mpr ⟨hl,hxl⟩),
    mb _ (mem_filter.mpr ⟨hr,hxr⟩),ax,xb⟩
  · exact_mod_cast ax.trans_le xb
  · intro y hy
    rcases lt_or_ge (y:ℝ) x with h|h
    · exact Or.inl (ma y (mem_filter.mpr ⟨hy,h⟩))
    · exact Or.inr (mb y (mem_filter.mpr ⟨hy,h⟩))

variable {J t : ℕ} {e : Fin (C J t) → ℤ} {d : ℚ × ℚ}

theorem lower_mark (e : Fin (C J t) → ℤ) : 1/(b t:ℚ) ∈ cutMarks J t e :=
  mem_insert_self ..

theorem upper_mark (e : Fin (C J t) → ℤ) : (b t:ℚ) ∈ cutMarks J t e :=
  mem_insert_of_mem (mem_insert_self ..)

theorem mark_cut {x : ℚ} (h : x ∈ marks J t e) : x ∈ cutMarks J t e :=
  mem_insert_of_mem (mem_insert_of_mem h)

theorem raw_marks_card (e : Fin (C J t) → ℤ) : (marks J t e).card ≤ C J t * U J t * 2 := by
  have pc : (primes J t).card ≤ U J t := by
    have h : (primes J t).card ≤ (Finset.Icc 1 (U J t)).card := by
      refine card_le_card_of_injOn (fun p => p.val) ?_ Nat.Primes.coe_nat_injective.injOn
      intro p hp
      exact mem_Icc.mpr ⟨p.property.one_le,Nat.le_of_lt_succ (mem_range.mp (mem_subtype.mp hp))⟩
    simpa using h
  refine card_image_le.trans ?_
  rw [card_product, card_product,card_univ,Fintype.card_fin,
    show ({0,1} : Finset ℕ).card = 2 by simp]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pc)

theorem marks_card (e : Fin (C J t) → ℤ) : (cutMarks J t e).card ≤ 4 * C J t * U J t := by
  have hm := raw_marks_card e
  have one : 1 ≤ C J t * U J t := Nat.mul_pos (C_pos ..) (U_pos ..)
  unfold cutMarks
  refine (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) _).trans ?_)
  nlinarith only [hm,one]

theorem selected_on_gap_of {x y : ℝ} {E : Finset ℚ} (hd : d ∈ gaps E)
    (inc : marks J t e ⊆ E)
    (hx : x ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ)) (hy : y ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ)) :
    selected J t e x = selected J t e y := by
  have same (r : ℚ) (hr : r ∈ marks J t e) : (r:ℝ) < x ↔ (r:ℝ) < y := by
    rcases (mem_gaps.mp hd).2.2.2 _ (inc hr) with lo|hi
    · have h : (r:ℝ) ≤ d.1 := by exact_mod_cast lo
      exact iff_of_true (h.trans_lt hx.1) (h.trans_lt hy.1)
    · have h : (d.2:ℝ) ≤ r := by exact_mod_cast hi
      exact iff_of_false (hx.2.trans h).not_gt (hy.2.trans h).not_gt
  ext p
  rw [mem_selected,mem_selected]
  refine and_congr_right fun hp => exists_congr fun i => and_congr ?_ ?_
  · exact same _ (endpoint_mark e hp i _ (Or.inl rfl))
  · simpa only [not_lt] using not_congr (same _ (endpoint_mark e hp i _ (Or.inr rfl)))

theorem selected_on_gap {x y : ℝ} (hd : d ∈ gaps (cutMarks J t e))
    (hx : x ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ)) (hy : y ∈ Set.Ioc (d.1:ℝ) (d.2:ℝ)) :
    selected J t e x = selected J t e y := by
  exact selected_on_gap_of hd (fun _ h => mark_cut h) hx hy

theorem mem_failed :
    d ∈ failed J t e ↔ d ∈ gaps (cutMarks J t e) ∧
      1/(b t:ℚ) ≤ d.1 ∧ d.2 ≤ (b t:ℚ) ∧
      ¬ Pass (m J t) (selected J t e d.2) := by
  rw [failed,mem_filter,← Bool.not_eq_true,passAt_iff]

theorem failed_bounds (hd : d ∈ failed J t e) :
    1/(b t:ℝ) ≤ (d.1:ℝ) ∧ (d.1:ℝ) < d.2 ∧ (d.2:ℝ) ≤ b t := by
  obtain ⟨gap,l,r,_⟩ := mem_failed.mp hd
  have h : d.1 < d.2 := (mem_gaps.mp gap).2.2.1
  have left : ((1/(b t:ℚ):ℚ):ℝ) ≤ (d.1:ℝ) := Rat.cast_le.mpr l
  push_cast at left
  exact ⟨left,by exact_mod_cast h,by exact_mod_cast r⟩

theorem failed_sep {g : ℚ × ℚ} (hd : d ∈ failed J t e) (hg : g ∈ failed J t e)
    (hne : d ≠ g) : (d.2:ℝ) ≤ g.1 ∨ (g.2:ℝ) ≤ d.1 := by
  exact_mod_cast gaps_sep (mem_failed.mp hd).1 (mem_failed.mp hg).1 hne

theorem failed_clear (hd : d ∈ failed J t e) {p : Nat.Primes} (hp : p ∈ primes J t)
    (i : Fin (C J t)) (k : ℕ) (hk : k = i.val ∨ k = i.val+1) :
    (2:ℝ)^(e i)*z J t k*X J t/p.val ≤ d.1 ∨
    (d.2:ℝ) ≤ (2:ℝ)^(e i)*z J t k*X J t/p.val := by
  rw [← endpoint_cast]
  exact_mod_cast (mem_gaps.mp (mem_failed.mp hd).1).2.2.2 _ (mark_cut (endpoint_mark e hp i k hk))

theorem failed_count (e : Fin (C J t) → ℤ) : (failed J t e).card ≤ 4 * C J t * U J t :=
  (card_filter_le _ _).trans ((gaps_card _).trans (marks_card e))

end Disk.Binary
