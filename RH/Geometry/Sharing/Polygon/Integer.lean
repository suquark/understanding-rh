module
public import RH.Geometry.Sharing.Polygon.Price
import Mathlib.Tactic.Linarith

/-! The cost of a bounded sum of integers and a zero face at that sum.
Only the equation consumes a nonconstant common label. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice

variable {E I K : Type} [Field K] [Finite E] [Fintype I] {V : View Plane E}
    {Ω : Type*} {G : Filter Ω} (P : PPrice K G)
    {s : Finset Plane} {L b : ℕ}

def select (T : E → K) (accept : E → Prop) (x : E) : K :=
  if accept x then T x else 0

theorem integer_test (hs : s.Nonempty) (a : I → E → ℕ) (f : I → E → ℤ)
    {test : E → Prop} {T : E → K} (live : V.expand T ≠ 0)
    (out : V.expand (select T test) ≠ 0)
    (hold : ∀ i, ∃ p ∈ s, V.Has p (a i) ∧ V.Has p (f i)) (hb : b < L)
    (small : ∀ x, (∑ i, a i x) < L)
    (pos : ∀ x, (∑ i, a i x) = b → 0 ≤ ∑ i, f i x)
    (yes : ∀ x, test x ↔ (∑ i, a i x) = b ∧ (∑ i, f i x) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in G, P.seen V (select T test) w ≤ P.seen V T w + tprice P s (Fin L) w + ε := by
  let := Fintype.ofFinite E
  have : Nonempty (Fin L) := ⟨⟨b,hb⟩⟩
  let B := Finset.univ.sup (fun z : I × E => (f z.1 z.2).toNat)
  let t (i : I) (x : E) := ((B:ℤ)-f i x).toNat
  let m := Fintype.card I * B
  have total (x) : ((∑ i, t i x : ℕ) : ℤ) = m - ∑ i, f i x := by
    have eq (i) : (t i x : ℤ) = (B:ℤ)-f i x := by
      have u : (f i x).toNat ≤ B :=
        Finset.le_sup (f:=fun z : I × E => (f z.1 z.2).toNat) (Finset.mem_univ (i,x))
      exact Int.toNat_of_nonneg (by omega)
    rw [Nat.cast_sum]
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      m,Nat.cast_mul]
  obtain ⟨c,d,h⟩ := keep_top K hb m
  let w (i : I) (k : Fin L) (x : E) := k.val*a i x+t i x
  let u (x : E) : K := if test x then 1 else 0
  have ok (x) : (polynomial c w x).natDegree ≤ d ∧ (polynomial c w x).coeff d = u x := by
    have ht := total x
    have h' := h _ (∑ i, t i x) (small x) (fun e => by have := pos x e;omega)
    have iff : ((∑ i, a i x)=b ∧ (∑ i,t i x) = m) ↔ test x := by
      rw [yes];omega
    simpa only [polynomial,w,Finset.sum_add_distrib,←Finset.mul_sum,iff,u] using h'
  have keep : (fun x => T x*u x) = select T test := by
    funext x
    simp only [select,u]
    split <;> simp
  rw [←keep] at out ⊢
  apply charge_polynomial P hs live out (fun x => (ok x).1) (fun x => (ok x).2) _ he
  intro i
  obtain ⟨p,hp,h1,h2⟩ := hold i
  refine ⟨p,hp,fun k x y e => ?_⟩
  simp only [w,t,h1 e,h2 e]

end PlanarPrice
end
