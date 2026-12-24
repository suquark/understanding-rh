module
public import RH.Prices.WireGrid.Direct.DirectBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Clear the denominators of the package sizes by a common repetition.
Use a compatible length in the same test to descend to one copy. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Finset
open scoped Classical Pointwise
namespace FiniteStock.Direct
variable {K S : Type} [Field K] {x : Obj K S} {V : Set (Obj K S)}

theorem root {b : ℕ} (hb : 0 < b) (live : Live V)
    (ok : CertifiedSpan (x^b) (V^b)) : CertifiedSpan x V := by
  apply CertifiedSpan.of_blocks live
  intro c e hc he
  obtain ⟨A,finite,sub,τ,hit⟩ := ok.cheap (c*b) ((1/(e:ℝ))*b) (by positivity) (by positivity)
  refine ⟨pad b A,finite.image _,Ready.extend hb sub,b,hb,τ,fun n hn => ?_⟩
  rw [pow_mul,Nat.cast_mul,← mul_assoc,← mul_assoc]
  exact (hit n hn).mono (words_pad hb) le_rfl le_rfl

theorem root_order {b : ℕ} (hb : 0 < b) (live : Live V)
    (ok : CertifiedOrder {x^b} (V^b)) : CertifiedOrder {x} V := by
  rintro T _ _ f _ rfl m s z h
  by_cases hz : z = 0
  · rw [hz]
    exact CertifiedSpan.zero _
  have hs := left_ne_zero_of_mul (h.ne hz)
  apply root hb ((Live.singleton hs).mul ((live.map f).pow m))
  rw [mul_pow, Set.singleton_pow, ← pow_mul, mul_comm m b,pow_mul,← Set.image_pow]
  apply ok T f _ rfl m (s^b)
  rw [map_pow,←pow_mul,mul_comm b m,pow_mul,←mul_pow]
  exact h.pow b

lemma extend {m n : ℕ} (live : Live V) (h : x ∈ V^n) (le : n ≤ m) :
    ∃ y ∈ V^m, y.Res x := by
  obtain ⟨z,hz,nz⟩ := live.pow (m-n)
  refine ⟨x*z,?_,by simpa using (Obj.Res.refl x).mul (Obj.Res.one nz)⟩
  have ok := Set.mul_mem_mul h hz
  rwa [← pow_add,Nat.add_sub_of_le le] at ok

lemma prod_pack {I : Type*} (s : Finset I) (X : I → Obj K S) (l : I → ℕ)
    (h : ∀ i, X i ∈ V^(l i)) : (∏ i ∈ s, X i) ∈ V^(∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact Set.mul_mem_mul (h i) ih

structure Packs (d : Tariff K S) (V : Set (Obj K S)) (a : ℝ) : Prop where
  pos : 0 < a
  live : Live V
  get : ∀ i, ∃ b : ℕ, 0 < b ∧ d.B i ^ b ∈ V ∧ a ≤ (b:ℝ)*d.cost i

theorem purchase {d : Tariff K S} {a : ℝ} (pack : Packs d V a)
    (m : ℕ) : CertifiedOrder (stock d (m*a)) (V^m) := by
  choose b hb ready fee using pack.get
  let D := ∏ i, b i
  have hD : 0 < D := prod_pos fun i _ => hb i
  have dvd (i : d.I) : b i ∣ D := dvd_prod_of_mem _ (mem_univ i)
  choose z hz using dvd
  suffices ∀ x ∈ stock d (m*a), CertifiedOrder {x} (V^m) from
    many this (CertifiedOrder.of_sub Set.Subset.rfl)
  rintro _ ⟨n,hn,rfl⟩
  let w (i : d.I) := z i * n i
  have budget : ∑ i, w i ≤ m*D := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ pack.pos
    rw [Nat.cast_sum,Finset.sum_mul]
    calc
      _ ≤ ∑ i, (D:ℝ) * (n i * d.cost i) := by
        apply sum_le_sum
        intro i _
        calc
          _ ≤ w i * ((b i:ℝ)*d.cost i) :=
            mul_le_mul_of_nonneg_left (fee i) (Nat.cast_nonneg _)
          _ = _ := by rw [hz i]; simp only [w,Nat.cast_mul]; ring
      _ ≤ _ := by
        rw [← mul_sum,Nat.cast_mul,mul_comm (m:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
  have supply : (∏ i, d.B i ^ n i)^D ∈ V^(∑ i, w i) := by
    rw [← Finset.prod_pow]
    apply prod_pack
    intro i
    rw [← pow_mul,mul_comm (n i),hz i,Nat.mul_assoc,pow_mul (d.B i)]
    exact Set.pow_mem_pow (ready i)
  apply root_order hD (pack.live.pow m)
  rw [← pow_mul]
  obtain ⟨y,mem,h⟩ := extend pack.live supply budget
  exact Dominated.tx (by rintro _ rfl; exact ⟨_,mem,h⟩)

end FiniteStock.Direct
end
