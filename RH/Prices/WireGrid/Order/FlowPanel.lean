module
public import RH.Prices.WireGrid.Data.SingleFrame
public import RH.Prices.Transit.PayRows
import Mathlib.Tactic.Linarith

/-! A single predecessor suffices. Replacing X ≤ Y by X ⊔ Y ≤ Y
makes each price difference nonnegative. The product therefore
detects every failure, even when the other differences vanish. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open FiniteStock
open scoped Classical
namespace FiniteStock.Flow
variable {K ι : Type} [Field K] {X Y : Menu K ι}

lemma pack (l : List (Menu K ι × Menu K ι))
    (ok : ∀ a ∈ l, Cert a.1 a.2) : Cert (lhs l) (rhs l) := by
  induction l with
  | nil => exact Cert.laws.refl _
  | cons a l ih =>
    exact Cert.laws.mul (Cert.laws.sup_le (ok a List.mem_cons_self) (Cert.laws.refl _))
      (ih (fun b h => ok b (List.mem_cons_of_mem _ h)))

lemma Test.pack (b : Test K ι)
    (yes : ∀ q ∈ b.asks, Menu.Allowed q.1 q.2) : Cert (lhs b.list) (rhs b.list) := by
  apply Flow.pack
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  exact (yes w.val w.property).choose_spec

lemma cert_pay (A : Rows K ι) (r : Cert X Y) :
    ∀ᶠ p in A.rows, pay p X ≤ pay p Y := by
  have small (x : Obj K ι) (hx : x ∈ X) : ∀ᶠ p in A.rows, x ≠ 0 → p x ≤ pay p Y := by
    by_cases live : x ≠ 0
    case neg => exact Eventually.of_forall fun _ h => (live h).elim
    have one : Menu.single x live ≤ X := Menu.le_iff.mpr (by intro t ht; rw [show t=x from ht]; exact hx)
    filter_upwards [A.laws.tx live ((Cert.laws.of_le one).comp r)] with p h _
    obtain ⟨y,hy,k⟩ := h
    exact k.trans (le_pay _ hy)
  filter_upwards [pay_ne_max A X,(eventually_all_finite X.finite).mpr small] with p h l
  obtain ⟨x,hx,nx,eq⟩ := h
  exact eq.trans_le (l _ hx nx)

lemma unpack (A : Rows K ι) (l : List (Menu K ι × Menu K ι)) :
    ∀ᶠ p in A.rows, pay p (rhs l) ≤ pay p (lhs l) ∧
      (pay p (lhs l) ≤ pay p (rhs l) → ∀ a ∈ l, pay p a.1 ≤ pay p a.2) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => ⟨le_rfl,by simp⟩
  | cons a l ih =>
    filter_upwards [ih,pay_mul A (a.1 ⊔ a.2) (lhs l),pay_mul A a.2 (rhs l)] with p h left right
    have u : pay p a.1 ≤ pay p (a.1 ⊔ a.2) :=
      pay_le_iff.mpr fun _ hx => le_pay _ (Menu.mem_sup.mpr (.inl hx))
    have v : pay p a.2 ≤ pay p (a.1 ⊔ a.2) :=
      pay_le_iff.mpr fun _ hx => le_pay _ (Menu.mem_sup.mpr (.inr hx))
    change pay p (a.2*rhs l) ≤ pay p ((a.1 ⊔ a.2)*lhs l) ∧
      (pay p ((a.1 ⊔ a.2)*lhs l) ≤ pay p (a.2*rhs l) → _)
    rw [left,right]
    refine ⟨add_le_add v h.1,fun cmp z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · linarith only [cmp,h.1,u]
    exact h.2 (by linarith only [cmp,v]) z hz

lemma Test.passes (b : Test K ι) (h : Cert (lhs b.list) (rhs b.list)) (A : Rows K ι) :
    ∀ᶠ p in A.rows, b.Pass (pay p) := by
  have nn (x : Menu K ι) : ∀ᶠ p in A.rows, 0 ≤ pay p x := by
    obtain ⟨y,hy⟩ := x.nonempty
    filter_upwards [A.laws.nonneg y] with p v
    exact v.trans (le_pay _ hy)
  filter_upwards [cert_pay A h,unpack A b.list,(eventually_all_finset b.columns).mpr (fun x _ => nn x),
    (eventually_all_finset b.columns).mpr (fun i _ =>
      (eventually_all_finset b.columns).mpr fun j _ => pay_mul A i j)] with p cap ok pos mul
  refine ⟨pos,fun i hi j hj _ => mul i hi j hj,?_⟩
  intro q hq _ _
  have mem : (q.1,q.2.sup' (b.live _ hq) id) ∈ b.list := by
    exact List.mem_map.mpr ⟨⟨q,hq⟩,by simp,rfl⟩
  have hit := ok.2 cap _ mem
  obtain ⟨y,hy,eq⟩ := pay_max p (q.2.sup' (b.live _ hq) id)
  obtain ⟨m,hm,hy⟩ := (Menu.mem_sup' _).mp hy
  exact ⟨m,hm,hit.trans (eq.trans_le (le_pay _ hy))⟩

end FiniteStock.Flow
end
