module
public import RH.Digits.Recovery.High.TurnShared
public import RH.Digits.Recovery.High.Bank

/-! From a table of initial pairs, produce the full high digit. After
each branch has been signed, sum all products at the inverse-permuted
lane to recover the integer passed to the next calculation. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open Fan.PulseCode NumberField OAI.NumberTheory.Transcendence.Tensor

structure Run (X W : Type) (n : ℕ) where
  E : Type
  data : DigitLabels.Data E
  sheet : Sheet X W E n

def finish {X W E : Type} {n : ℕ} (a : Sheet X W E n) (d : DigitLabels.Data E) (B M : ℚ) :
    Run X W n :=
  let o := a.splitAll B M d
  ⟨_,o.data,a.update B o⟩

def high (q b m n k len : ℕ) [NeZero q] (a : Labels q n → Start n Pairs) :
    Run (Factors b m) (Products b m k) n :=
  let y := plan b m n k (Initial.rows q n b) a
  let r := entries b k (Initial.index ∘ y.old) y.value
  let M := (b:ℚ)^210
  let B := ((len:ℚ) * M)^60
  finish r y.data B M

variable {X W E F : Type} {n : ℕ}

def Sheet.total (a : Sheet X W E n) (l : Fin n) (e : E) : ℤ :=
  let := a.tokens.eq
  ∑ w ∈ a.tokens.all.toFinset, a.w w ((a.perm w e).symm l) e

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

theorem Sheet.Links.total_eq {a : Sheet X W E n} {bank : SeedBank K n F}
    {u : F ≃ E} {i : X ≃ bank.X} {j : W ≃ bank.W} (h : a.Links bank u i j)
    {V : View Plane F} {o : Sig n F (𝓞 K)} {q m C : ℕ} {Z : ℝ}
    (seen : bank.SeenAt q m C Z V o) (l : Fin n) (e : F) :
    a.total l (u e) = chartIntegral K (o l e) := by
  let := a.tokens.eq
  let : Fintype W := Fintype.ofEquiv bank.W j.symm
  have all : a.tokens.all.toFinset = (Finset.univ : Finset W) := by
    ext w
    exact iff_of_true (List.mem_toFinset.mpr (a.tokens.cover w)) (Finset.mem_univ _)
  rw [Sheet.total,all,seen.eq]
  simp only [Finset.sum_apply,map_sum,scramble]
  refine Fintype.sum_equiv j _ _ ?_
  intro w
  rw [h.perm_eq,h.w_eq]

def Run.receipt (r : Run X W n) (V : View Plane F) (o : Sig n F (𝓞 K))
    (bank : SeedBank K n F) : Prop :=
  ∃ (u : F ≃ r.E) (i : X ≃ bank.X) (j : W ≃ bank.W),
    Fan.IntegerPad.Displays r.data u V ∧ r.sheet.Links bank u i j ∧
    ∀ l e, r.sheet.total l (u e) = chartIntegral K (o l e)

theorem Run.receipt.listed {r : Run X W n} {V : View Plane F} {o : Sig n F (𝓞 K)}
    {bank : SeedBank K n F} (h : r.receipt V o bank) : DigitLabels.Printed V := by
  obtain ⟨u,_,_,v,_,_⟩ := h
  exact ⟨⟨r.data.labels.change u.symm,r.data.cols.map (DigitLabels.Column.pull u)⟩,v⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
