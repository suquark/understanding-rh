module
public import RH.Prices.Market.RowBill
public import RH.Prices.Purchases.BuyDifference

@[expose] public section
/-! The same two-alternative comparison pays for each forward difference.
Its price can depend on the row that evaluates the entire expression. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open TensorHeight.Spool TensorHeight.Request
variable {K S T B : Type} [Field K]

open ShortFit.Batch (combine combine_pick combine_succ delta)

variable {p : InsertRows.Rows K S} {x : Obj K S} {a b d : Price K S → ℝ}
  {I X : Type} [Finite I] [Fintype X] {L : Layout S X}

def Fee (p : InsertRows.Rows K S) (x : Obj K S) (a : Price K S → ℝ) :=
  x ≠ 0 → ∀ᶠ u in p.rows, u x ≤ a u

lemma Fee.mono (h : Fee p x a) (l : ∀ u, a u ≤ b u) : Fee p x b :=
  fun nz => (h nz).mono fun u k => k.trans (l u)

lemma Fee.mul {y : Obj K S} (h : Fee p x a) (k : Fee p y b) :
    Fee p (x*y) (fun u => a u + b u) := by
  intro nz
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp nz
  filter_upwards [h nx,k ny,p.laws.mul nx ny] with u l r e
  exact e.trans_le (add_le_add l r)

lemma Fee.mark (h : Fee p x b) (g : I → S) :
    Fee p (x * (Raw.label K g Bool).obj) (fun u => b u + label u g) :=
  h.mul (fun _ => p.laws.res (Raw.label_le_bits K g (X:=Bool) (Y:=Fin 2) (by simp [bits])))

lemma Fee.sum (g : I → S) (hg : L.supp ⊆ Set.range g) {v : Bool → X → K}
    (h : ∀ i, Fee p (Raw.of L (v i)).obj b) :
    Fee p (Raw.of L (∑ i, v i)).obj (fun u => b u + label u g) := by
  intro live
  obtain ⟨i,hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    apply live
    apply Raw.obj_zero.mpr
    change ∑ i, v i = 0
    exact Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)
  let y (j) := (Raw.of L (v j)).obj * (Raw.label K g Bool).obj
  have each (j) : ∀ᶠ u in p.rows, u (y j) ≤ b u + label u g := by
    by_cases nz : y j = 0
    · filter_upwards [p.laws.zero,p.laws.nonneg (Raw.of L (v i)).obj,h i hi,p.laws.nonneg (Raw.label K g (Fin 2)).obj] with u z k b' cost
      rw [nz,show u 0 = 0 from z]
      exact add_nonneg (k.trans b') cost
    · exact (h j).mark g nz
  let V : Menu K S := ⟨Set.range y,Set.finite_range _,y i,Set.mem_range_self _,
    mul_ne_zero hi (Raw.label_ne _ _ _)⟩
  have hit := p.laws.tx live (.plus L v g hg V live (fun _ => Set.mem_range_self _))
  filter_upwards [hit,eventually_all.mpr each] with u h k
  obtain ⟨_,⟨j,rfl⟩,e⟩ := h
  exact e.trans (k j)


lemma Fee.change {z : Obj K S} {y : Obj K S} (h : Fee p z d) (r : z.Res y) : Fee p y d := by
  intro live
  filter_upwards [h (r.ne live),p.laws.res r] with a b e
  exact e.trans b

private lemma Fee.cons {n : ℕ} {v : X → K} {w : (Fin n → X) → K}
    {P Q : Price K S → ℝ} (a : Fee p (Raw.of L v).obj P)
    (b : Fee p (Raw.of (L.pow n) w).obj Q) :
    Fee p (Raw.of (L.pow (n+1)) (fun x => v (x 0) * w (fun i => x i.succ))).obj (fun t => P t + Q t) := by
  let read (x : Fin (n+1) → X) := (x 0,fun i : Fin n => x i.succ)
  have local' : (L.pow (n+1)).Local (L.prod (L.pow n)) read :=
    fun _ _ _ h => ⟨h _,fun _ => h _⟩
  apply (a.mul b).change
  exact Obj.res_obj.mpr (Layout.res_pull (tmul v w) local')

/-- All coefficients of orders below r vanish. On the branch labelled u
one forward difference lowers that cutoff by at most one. -/
theorem Fee.combine_bound {v u : X → K} {P : Price K S → ℝ} {gap : ℝ} {g : I → S}
    (support : L.supp ⊆ Set.range g) (nonneg : 0 ≤ gap)
    (main : Fee p (Raw.of L v).obj (fun t => P t - label t g))
    (rest : Fee p (Raw.of L u).obj (fun t => P t - gap - label t g))
    (n r : ℕ) (a : ℕ → K) (early : ∀ j < r, a j = 0) :
    Fee p (Raw.of (L.pow n) (combine v u a n)).obj (fun t => n * P t-r*gap) := by
  induction n generalizing r a with
  | zero =>
    have eq : combine v u a 0 = fun _ => a 0 := by
      ext x
      simp [combine,countOnes,onePositions]
    rw [eq]
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · simp only [Nat.cast_zero,zero_mul,sub_zero]
      have unit : Fee p 1 (fun _ => 0) := fun _ => p.laws.one.mono fun _ e => e.le
      exact unit.change (Obj.Res.pure one_ne_zero ((L.pow 0).pure_const _))
    · rw [early 0 hr]
      exact fun ne => False.elim (ne (Raw.obj_zero.mpr rfl))
  | succ n ih =>
    have low (j) (hj : j < r-1) : delta a j = 0 := by
      rw [delta, early (j+1) (by omega),early j (by omega),sub_self]
    let left (x : Fin (n+1) → X) := v (x 0)*combine v u a n (fun i => x i.succ)
    let right (x : Fin (n+1) → X) := u (x 0)*combine v u (delta a) n (fun i => x i.succ)
    let branches (i : Bool) := if i then left else right
    let d (t : Price K S) := ((n+1:ℕ):ℝ)*P t - r*gap
    have each (i : Bool) : Fee p (Raw.of (L.pow (n+1)) (branches i)).obj (fun t => d t - label t g) := by
      cases i
      · refine (rest.cons (ih (r-1) _ low)).mono (fun t => ?_)
        have many : (r:ℝ) ≤ ((r-1:ℕ):ℝ)+1 := by exact_mod_cast (show r ≤ r-1+1 by omega)
        unfold d
        rw [Nat.cast_succ]
        linarith only [mul_le_mul_of_nonneg_right many nonneg]
      · refine (main.cons (ih r _ early)).mono (fun t => ?_)
        unfold d
        rw [Nat.cast_succ]
        exact le_of_eq (by ring)
    have sum : ∑ i, branches i = combine v u a (n+1) := by
      rw [Fintype.sum_bool]
      exact funext fun x => (combine_succ v u a n x).symm
    have fee := Fee.sum g ((L.supp_pow _).trans support) each
    simpa only [sum,d,sub_add_cancel] using fee


variable {v : X → K}
/-- Pay once per coordinate. The target coefficient chooses k marked letters.
The decrease from an extra marked letter is α r (M+N). -/
theorem split {f : I → S} (support : L.supp ⊆ Set.range f)
    (e : X → K) {g r α : ℝ} {ε : Price K S → ℝ} {M N : ℕ}
    (hs : 0 ≤ α) (hr : 0 ≤ r)
    (main : Fee p (Raw.of L v).obj (fun t => α*(g-20+r*M)+ε t-label t f))
    (rest : Fee p (Raw.of L (v-e)).obj (fun t => α*(g-20-r*N)+ε t-label t f))
    {n : ℕ} (k : Fin (n+1)) :
    Fee p (Raw.of (L.pow n) (binaryPart (fun i => if i then v-e else e) k)).obj
      (fun t => n*(α*(g-20)+ε t) - α*r*((k.val*(N:ℤ) +
        ((n:ℤ)-k.val)*(-(M:ℤ)) : ℤ):ℝ)) := by
  let P (t : Price K S) := α*(g-20+r*M)+ε t
  let gap := α*r*(M+N:ℝ)
  have u : Fee p (Raw.of L (v-e)).obj (fun t => P t-gap-label t f) := by
    refine rest.mono (fun t => ?_)
    unfold P gap
    exact le_of_eq (by ring)
  have fee := Fee.combine_bound (P:=P) support (show 0 ≤ gap by unfold gap; positivity)
    main u n k.val (fun j => if j = k.val then 1 else 0) (fun i hi => ite_eq_right hi.ne)
  rw [combine_pick,sub_sub_cancel] at fee
  refine fee.mono (fun t => ?_)
  unfold P gap
  push_cast
  exact le_of_eq (by ring)


end FiniteStock
