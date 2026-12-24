module
public import RH.Prices.Fractions.AffTests
public import RH.Prices.Interpolate.FreeRows
public import RH.Tensor.Wires.Broadcast

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter ShortFit
open scoped Classical Pointwise
open Menu ShortFit.Batch

namespace FiniteStock.WireGrid
variable {K S : Type} {ι : Type*} [Field K] (A : ι → Obj K S) (u : ι → ℝ)

/-- Only words in the original letters may occur on the right.
The empty word costs zero. Distinct words may give the same array. -/
private def pays (M : Menu K S) (b : ℝ) : Prop :=
  ∃ W : Menu K S, Cert M W ∧ ∀ y ∈ W, y ≠ 0 ∧
    ∃ w : List ι, (w.map A).prod = y ∧ (w.map u).sum ≤ b

private theorem budget_words : Tropical.Budget Cert (pays A u) where
  one := by
    refine ⟨1,Cert.laws.refl _,fun y hy => ?_⟩
    rw [Menu.mem_one.mp hy]
    exact ⟨one_ne_zero,[],rfl,le_rfl⟩
  mono := by
    rintro _ _ _ r ⟨W,t,h⟩
    exact ⟨W,Cert.comp r t,h⟩
  mul := by
    rintro _ _ _ _ ⟨P,f,p⟩ ⟨Q,g,q⟩
    refine ⟨P*Q,Cert.laws.mul f g,?_⟩
    rintro _ ⟨y,hy,z,hz,rfl⟩
    obtain ⟨ny,a,ea,ba⟩ := p y hy
    obtain ⟨nz,b,eb,bb⟩ := q z hz
    refine ⟨mul_ne_zero ny nz,a++b,?_,?_⟩
    · rw [List.map_append,List.prod_append,ea,eb]
    rw [List.map_append,List.sum_append]
    exact add_le_add ba bb
  sup := by
    rintro _ _ _ _ ⟨P,f,p⟩ ⟨Q,g,q⟩
    refine ⟨P⊔Q,Cert.laws.sup f g,fun y hy => ?_⟩
    rcases hy with h|h
    · obtain ⟨ny,a,ea,ba⟩ := p y h
      exact ⟨ny,a,ea,le_max_of_le_left ba⟩
    obtain ⟨ny,b,eb,bb⟩ := q y h
    exact ⟨ny,b,eb,le_max_of_le_right bb⟩

private theorem budget_nneg (nu : ∀ i, 0 ≤ u i) {M : Menu K S} {b : ℝ}
    (paid : pays A u M b) : 0 ≤ b := by
  obtain ⟨W,_,h⟩ := paid
  obtain ⟨y,hy,_⟩ := W.live
  obtain ⟨_,w,_,hw⟩ := h y hy
  refine le_trans (List.sum_nonneg ?_) hw
  intro x mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact nu i

variable [Fintype S]

/-- For one fixed anchor, every spoke can be obtained by restricting
a word. A spoke need not itself be a letter. -/
def Spokes : Prop :=
  ∃ o : S, ∀ i : S, ∃ w : List ι, (w.map A).prod.Res (Raw.edge K i o (Fin 2)).obj

private theorem pay_all (wire : Spokes A)
    (M : Menu K S) : ∃ b, pays A u M b := by
  obtain ⟨o,spoke⟩ := wire
  have star (t : Finset S) : ∃ w : List ι,
      (w.map A).prod.Res (∏ i ∈ t, (Raw.edge K i o (Fin 2)).obj) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[],by rw [Finset.prod_empty]; exact Obj.Res.refl _⟩
    | @insert i t hi ih =>
      obtain ⟨v,hv⟩ := spoke i
      obtain ⟨w,hw⟩ := ih
      refine ⟨v++w,?_⟩
      rw [List.map_append,List.prod_append,Finset.prod_insert hi]
      exact hv.mul hw
  obtain ⟨w,paid⟩ := star Finset.univ
  have h : (w.map A).prod.Res (coin K S) := paid.trans (FiniteMirror.Direct.broadcast o id)
  let C := single (coin K S) coin_ne
  obtain ⟨b,hb⟩ : ∃ b, pays A u C b := by
    have nz := h.ne coin_ne
    refine ⟨(w.map u).sum,single _ nz,Cert.localMap ?_,?_⟩
    · intro y hy
      rw [show y = coin K S from hy]
      exact ⟨_,rfl,h⟩
    intro y hy
    rw [Menu.mem_single _ |>.mp hy]
    exact ⟨nz,w,rfl,le_rfl⟩
  have byBits (n : ℕ) : ∃ c, pays A u (C^n) c := by
    induction n with
    | zero => rw [pow_zero]; exact ⟨0,(budget_words A u).one⟩
    | succ n ih =>
      obtain ⟨c,p⟩ := ih
      rw [pow_succ]
      exact ⟨c+b,(budget_words A u).mul p hb⟩
  obtain ⟨c,hc⟩ := byBits (bitBound M)
  have cap : Cert M (C^bitBound M) := by simpa only [one_mul] using caps 1 M
  exact ⟨c,(budget_words A u).mono cap hc⟩

variable [Finite ι]

/-- For coincident columns use a least listed charge, possibly zero.
Every other menu is supplied using the same family of wires. -/
private theorem charge (wire : Spokes A)
    (M : Menu K S) : ∃ b, pays A u M b ∧ ∀ i, ∀ h : A i ≠ 0,
      M = single _ h → b ≤ u i := by
  let := Fintype.ofFinite ι
  let I := Finset.univ.filter fun i => ∃ h : A i ≠ 0, M = single _ h
  by_cases e : I.Nonempty
  · obtain ⟨i,hi,minimal⟩ := I.exists_min_image u e
    obtain ⟨h,rfl⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨u i,⟨single _ h,Cert.laws.refl _,?_⟩,?_⟩
    · intro y hy
      rw [show y = A i from hy]
      exact ⟨h,[i],by simp,by simp⟩
    intro j hj eq
    exact minimal j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,eq⟩)
  obtain ⟨b,hb⟩ := pay_all A u wire M
  refine ⟨b,hb,fun j hj eq => ?_⟩
  exact (e ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,eq⟩⟩).elim

/-- A single lower bound and simultaneous upper bounds. The lower bound
does not supply a letter on the right hand side of the certificate. -/
theorem wire_menu (nu : ∀ i, 0 ≤ u i)
    (wire : Spokes A)
    {x : Obj K S} (hx : x ≠ 0) (L : ℝ)
    (exclude : ∀ R : InsertRows.Rows K S, (∀ i, ∀ᶠ p in R.rows, p (A i) ≤ u i) →
      (∀ᶠ p in R.rows, L ≤ p x) → False) :
    ∃ n : ℕ, 0 < n ∧ ∃ W : Menu K S, Cert ((single x hx)^n) W ∧
      ∀ y ∈ W, y ≠ 0 ∧ ∃ w : List ι, (w.map A).prod = y ∧
        (w.map u).sum < (n:ℝ)*L := by
  let X := single x hx
  choose fee available top using charge A u wire
  let r : Book K S := ⟨(· = X),fee,fun _ => L⟩
  by_contra none
  have ok : r.Works := by
    intro s
    refine ⟨pays A u,0,X,L,fun i => budget_nneg A u nu (available i),
      budget_words A u,fun i _ => available i,?_,?_⟩
    · rintro i _ (h : i = X)
      subst i
      refine ⟨1,0,?_,(budget_words A u).one,by simp [r]⟩
      rw [mul_one]
      exact Cert.laws.refl _
    intro n b paid
    rw [add_zero,mul_comm]
    by_contra! lt
    have hn : 0 < n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at lt
      exact lt.not_ge (budget_nneg A u nu paid)
    obtain ⟨W,c,t⟩ := paid
    apply none
    refine ⟨n,hn,W,c,fun y hy => ?_⟩
    obtain ⟨ny,w,eq,le⟩ := t y hy
    exact ⟨ny,w,eq,le.trans_lt lt⟩
  obtain ⟨F,live,law,_,high,low⟩ := Unfixed.prices r ok
  have bound : InsertRows.Bounded F := by
    intro y
    by_cases hy : y = 0
    · subst y
      exact ⟨0,law.zero.mono fun _ h => h.le⟩
    exact ⟨_,high _ hy⟩
  refine exclude ⟨F,live,law,bound⟩ ?_ (low x hx rfl)
  intro i
  by_cases h : A i = 0
  · rw [h]
    exact law.zero.mono fun _ z => z.le.trans (nu i)
  exact (high _ h).mono fun _ e => e.trans (top _ i h rfl)

end FiniteStock.WireGrid
end
