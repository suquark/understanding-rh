module
public import RH.Tensor.Repeat.Parts
public import RH.Tensor.Repeat.Replace
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks

open Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  [DecidableEq K] [Nonempty I] [Nonempty J]

/-- Any test on a tensor power that misses the sparse products must
have large coefficients. This estimate does not involve the supply count. -/
theorem sparse {q h B D F : ℕ} (hh : 2 ≤ h) (hB : 1 ≤ B)
    (slack : F * (1 + 2 * Fintype.card I) ≤ h)
    (loss : ∀ j : ℕ, q < j → D * B ^ Fintype.card K < F ^ j)
    (X : I → ℤ) (Y : J → I → ℤ) (small : ∀ j, size (Y j) ≤ (B:ℤ))
    (test : ∀ f : I → ℤ, (∀ i, |f i| < (h:ℤ)) →
      (∀ j, f ⬝ᵥ Y j = 0) → f ⬝ᵥ X = 0)
    (f : (K → I) → ℤ) (hf : ∀ t, |f t| ≤ (D:ℤ))
    (van : ∀ s : Finset K, s.card ≤ q → ∀ (z : K → I) (y : K → J),
      ev f (mix s (fun i => Pi.single (z i) 1) (Y ∘ y)) = 0) :
    ev f (fun _ => X) = 0 := by
  classical
  let S := max B (size X).toNat
  have hs : 0 < S := lt_max_of_lt_left (by omega)
  have hbs : B ≤ S := le_max_left ..
  have sx : size X ≤ (S:ℤ) := by unfold S; omega
  have sy (j : J) : size (Y j) ≤ (S:ℤ) := (small j).trans (by exact_mod_cast hbs)
  have aux : (F:ℤ) * (1 + 2 * Fintype.card I) ≤ h := by exact_mod_cast slack
  obtain ⟨U,V,C,eq,rel,vsize⟩ :=
    parts h S hh hs X Y sy test sx (Nat.cast_nonneg F) aux
  let bad (s : Finset K) := ∃ a : K → Fin (h*S), ∃ y : K → J, ev f (mix s (U ∘ a) (Y ∘ y)) ≠ 0
  by_contra hne
  have univbad : bad univ := by
    by_contra hb
    apply hne
    rw [show (fun _ : K => X) = fun _ i => ∑ a, U a i by funext _ i; exact eq i,
      ev_sum]
    apply sum_eq_zero
    intro a _
    by_contra he
    exact hb ⟨a,fun _ => Classical.arbitrary J,by unfold mix; simpa [Function.comp] using he⟩
  let T := univ.filter bad
  obtain ⟨s,hs,hmin⟩ := exists_min_image T card ⟨univ,mem_filter.mpr ⟨mem_univ _,univbad⟩⟩
  obtain ⟨a,y,hy⟩ := (mem_filter.mp hs).2
  have large : q < s.card := by
    by_contra! h
    apply hy
    exact ev_coord f s (U ∘ a) (Y ∘ y) fun z => van s h z y
  have early (t : Finset K) (ht : t.card < s.card) (z : K → J) :
      ev f (mix t (U ∘ a) (Y ∘ z)) = 0 := by
    by_contra hn
    exact ht.not_ge (hmin t (mem_filter.mpr ⟨mem_univ _,a,z,hn⟩))
  have scale := replace (P:=((h*S:ℕ):ℤ)) f s (U ∘ a) (V ∘ a) Y y (C ∘ a)
    (fun i x => rel (a i) x) early
  have hp : (0:ℤ) < ((h*S:ℕ):ℤ) := by positivity
  have b := van_bound hp (Nat.cast_nonneg F) (B:=(B:ℤ)) (by omega) (Nat.cast_nonneg D)
    f hf s (U ∘ a) (V ∘ a) (Y ∘ y) (fun i => vsize (a i)) (fun i => small (y i)) scale hy
  exact (loss s.card large).not_ge (by exact_mod_cast b)

end TensorBlocks
