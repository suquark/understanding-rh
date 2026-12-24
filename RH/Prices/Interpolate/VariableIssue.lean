module
public import RH.Prices.Interpolate.RoundReal
public import RH.Prices.Sampling.FitDraft

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter Receipts
open scoped Classical Pointwise
namespace InsertRows
variable {K S T : Type} [Field K]
  (f : Bool → T → S) (t : Bool → ℝ)

namespace FixedPower
open Tropical.Units

/-- This fixed book is used only to reuse the proofs of the price axioms
for drafts. The actual integer upper bounds can be smaller on every row. -/
def wide (U : Obj K S → ℚ) : Book K T where
  mark _ := False
  fee X := (fee f (fun _ => 1) U X : ℝ)
  minimum _ := 0

variable (i : S → T) {z : Obj K S} (hz : z ≠ 0)

def Good (r : Book K T) (s : r.Packet) (p : Obj K S → ℝ) (a : Menu K T → ℕ) :=
  (∃ b : r.Bounds s, r.answer s b a) ∧
  (Menu.map i (single z hz) ∈ s.1.1 →
     ((s.2.2:ℝ)+1) * p z ≤ a (Menu.map i (single z hz)) + 1) ∧
  ∀ y (hy : y ≠ 0), single y hy ∈ s.1.1 →
    (a (single y hy) : ℝ) ≤ ((s.2.2:ℝ)+1) * boundReal f t p y + 2

variable [Finite T] {F : Filter (Obj K S → ℝ)}

/-- For each packet, every sufficiently late old row works. No neighbourhood
of the old prices is chosen, even for the finitely many protected entries. -/
theorem packet (left : ∀ j, Function.LeftInverse (f j) i)
    (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1)
    (law : Sheet F id) (U : Obj K S → ℚ) (nu : ∀ x, 0 ≤ U x)
    (cap : ∀ x, ∀ᶠ p in F, p x + 1 ≤ (U x:ℝ))
    (s : (wide f U).Packet) :
    ∀ᶠ p in F, ∃ a, Good f t i hz (wide f U) s p a := by
  let r := wide f U
  let L := (s.2.2 : ℝ)+1
  have lp : 0 < L := by unfold L; positivity
  let δ := 1/L
  have ds : δ ≤ 1 := (div_le_iff₀ lp).mpr (by unfold L; simp)
  have ld : L * δ = 1 := mul_div_cancel₀ _ lp.ne'
  let b : r.Bounds s := {
    lo := fun _ => 0
    hi := fun X => ⌈L * r.fee X⌉₊
    cap := fun X _ => Nat.le_ceil _
    top := by
      intro X _
      have a : 0 ≤ r.fee X := by
        change 0 ≤ (fee f (fun _ => 1) U X:ℝ)
        exact_mod_cast fee_pos f (fun _ => 1) U (fun _ => zero_le_one) nu X
      have le := Nat.ceil_lt_add_one (mul_nonneg lp.le a)
      change (⌈L * r.fee X⌉₊:ℝ) ≤ L * r.fee X + 2
      linarith only [le]
    low := fun _ _ h => (lt_irrefl _ h).elim
    base := by intro X _; change L * 0 ≤ (↑(0:ℕ) : ℝ) + 2; simp
  }
  let B := (insert 1 s.1.1).sup' (Finset.insert_nonempty ..) id
  let M := Menu.map (f false) B ⊔ Menu.map (f true) B
  have inside (X) (m : X ∈ s.1.1) (x) (hx : x ∈ X) (j : Bool) : Obj.map (f j) x ∈ M := by
    have le : X ≤ B := Finset.le_sup' id (Finset.mem_insert_of_mem m)
    cases j
    · exact Or.inl (Menu.mem_map.mpr ⟨x,le hx,rfl⟩)
    exact Or.inr (Menu.mem_map.mpr ⟨x,le hx,rfl⟩)
  let D := Finset.univ.sup' Finset.univ_nonempty (fun x : M => U x)
  have dom (x) (hx : x ∈ M) : U x ≤ D :=
    Finset.le_sup' (fun x : M => U x) (Finset.mem_univ (⟨x,hx⟩ : M))
  obtain ⟨x,hx⟩ := M.nonempty
  have nd := (nu x).trans (dom x hx)
  obtain ⟨n,big⟩ := exists_nat_gt ((energy s.1.1 b.hi:ℝ) + 2*L*D)
  have top : ∀ᶠ p in F, p z ≤ (U z:ℝ) := (cap z).mono fun _ a => le_trans
    (le_add_of_nonneg_right zero_le_one) a
  let m := ⌈L*(1+(D:ℝ))⌉₊
  have nd' : 0 ≤ (D:ℝ) := by exact_mod_cast nd
  have size : L*(1+(D:ℝ)) ≤ (m:ℝ) := Nat.le_ceil _
  have pm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) size
  have precision : (1+(D:ℝ))/m ≤ δ := by
    rw [div_le_div_iff₀ pm lp, one_mul,mul_comm]
    exact size
  have small : 1/(m:ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right nd') pm.le).trans (precision.trans ds)
  let w := weights m t
  obtain ⟨nw,sw,_⟩ := weights_bounds pm nn unit
  have ok := safe law i f w left nw sw hz n (M.finite.insert 1) (Set.mem_insert ..)
    top nd (one_div_pos.mpr pm)
  filter_upwards [ok,law.one,(eventually_all_finite M.finite).mpr
    (fun x _ => (law.nonneg x).and (cap x))] with p good one old
  let u := up m ∘ p
  have pos (x) : 0 ≤ u x := by unfold u up; simp only [Function.comp_apply]; positivity
  have price (x) (hx : x ∈ M) := up_bounds pm (p x) (old x hx).1
  have coarse (x) (h : x ∈ M) : u x ≤ U x := by
    have a : (u x:ℝ) ≤ (U x:ℝ) :=
      (price x h).2.2.trans ((add_le_add_right small _).trans (old x h).2)
    exact_mod_cast a
  let V := insert 1 (ticket u '' (M : Set (Obj K S)))
  have ev : 1 ∈ V := Set.mem_insert ..
  have secured := good V ((M.finite.image _).insert _) ev
    (by
      rintro _ (rfl | ⟨x,hx,rfl⟩)
      · exact ⟨Set.mem_insert .., one.trans_le (by simp [cost_one])⟩
      exact ⟨Set.mem_insert_of_mem _ hx,(price x hx).2.1⟩)
    (by
      rintro _ (rfl | ⟨x,hx,rfl⟩)
      · exact ⟨le_rfl,nd⟩
      exact ⟨pos x,(coarse _ hx).trans (dom x hx)⟩)
    (by
      rintro _ (rfl | ⟨x,hx,rfl⟩)
      · exact Or.inl rfl
      exact Or.inr (price x hx).1)
  let C := Menu.map i (single z hz)
  let lo (X) := if X = C then ⌊L * p z⌋₊ else 0
  let hi (X) := ⌈L * (fee f w u X : ℝ)⌉₊
  have hi_le (X) (m : X ∈ s.1.1) : hi X ≤ b.hi X := by
    have h : fee f w u X ≤ fee f (fun _ => 1) U X := by
      apply Finset.sup'_le
      intro y hy
      apply le_trans _ (Finset.le_sup' (fun y : X => rate f (fun _ => 1) U y) hy)
      apply Finset.sum_le_sum
      intro j _
      have e : w j ≤ 1 := (Finset.single_le_sum (f:=w) (fun j _ => nw j) (Finset.mem_univ j)).trans_eq sw
      exact mul_le_mul e (coarse _ (inside X m y.val y.property j)) (pos _) zero_le_one
    have h' : (fee f w u X : ℝ) ≤ (fee f (fun _ => 1) U X : ℝ) := by exact_mod_cast h
    exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left h' lp.le)
  have large : (energy s.1.1 hi:ℝ) + 2*L*D < n := by
    have h : energy s.1.1 hi ≤ energy s.1.1 b.hi :=
      Finset.sum_le_sum fun X m => Nat.pow_le_pow_left (hi_le X m) _
    exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr h) _) big
  have give : ∀ X ∈ s.1.1, pay f w V X (fee f w u X : ℝ) := by
    intro X m
    apply given f w u nw pos
    exact fun y hy j => Set.mem_insert_of_mem _ ⟨_,inside X m y hy j,rfl⟩
  have paid := budget f w ev
  have row : ∃ a, Row s.1.1 lo hi (r.ask s) a := by
    refine keep (C:=C) (w:=p z) Cert.laws paid (fun X => (fee f w u X:ℝ))
      s.1.1 give L lp (fun _ _ => Nat.le_ceil _) ?_ ?_ D n large secured
    · intro X _ h
      by_cases e : X = C
      · subst X
        refine ⟨1,0,by rw [mul_one];exact Cert.laws.refl _,paid.one,?_⟩
        simp only [lo,ite_true,mul_zero,zero_add] at h ⊢
        exact Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp h))
      simp [lo,e] at h
    · intro X _ Y _ h
      obtain ⟨⟨⟨x,y⟩,a⟩,_,e⟩ := Finset.mem_image.mp h
      change (x,y) = (X,Y) at e
      cases e
      exact a
  obtain ⟨a,h⟩ := row
  refine ⟨a,⟨b,fun X _ => Nat.zero_le _,fun X m => (h.cap _ m).trans (hi_le X m),
    h.anywhere,h.mul⟩,?_,?_⟩
  · intro m
    have le : ⌊L*p z⌋₊ ≤ a C := by simpa only [lo,ite_true] using h.low C m
    exact (Nat.lt_floor_add_one _).le.trans (add_le_add_left (Nat.cast_le.mpr le) _)
  intro y hy m
  have fee_le : (fee f w u (single y hy) : ℝ) ≤ boundReal f t p y + δ := by
    rw [fee_atom]
    have n (j) := (old _ (inside _ m y rfl j)).1
    have bound0 : p (Obj.map (f false) y) ≤ (D:ℝ) := by
      have h := inside _ m y rfl false
      exact (price _ h).2.1.trans (by exact_mod_cast (coarse _ h).trans (dom _ h))
    exact (round_rate f pm nn unit p y n bound0).trans (add_le_add_right precision _)
  have ne : 0 ≤ (fee f w u (single y hy) : ℝ) := by exact_mod_cast fee_pos f w u nw pos _
  have up := (Nat.cast_le.mpr (h.cap _ m) : (a (single y hy):ℝ) ≤ hi (single y hy))
  have le := up.trans (Nat.ceil_lt_add_one (mul_nonneg lp.le ne)).le
  change (a (single y hy):ℝ) ≤ L * boundReal f t p y + 2
  linarith only [le,mul_le_mul_of_nonneg_left fee_le lp.le,ld]

end FixedPower
end InsertRows
end
