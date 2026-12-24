module
public import RH.Geometry.Sharing.Polygon.Group
public import RH.Coefficients.Grading.SectorFamilyTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Amplification and the finite list of powers used by an integer test. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice
open Polynomial Certified.RationalRead.LocalBound.FiniteDemand

variable {E I J K : Type} [Field K] [Finite E] [Fintype I] [Fintype J] [Nonempty J]
    {V : View Plane E} {s : Finset Plane}
    {Ω : Type*} {G : Filter Ω}
    {w : I → J → E → ℕ} {c : J → K[X]} {d n B : ℕ}


variable (P : PPrice K G)

private lemma affordable (S : Finset Plane) (B D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ Ground.tax P.width S ((n*B+1)^D) ≤ (n:ℝ)*ε := by
  let a := P.width S * log 2 + 1
  let k := ⌈2*a/ε⌉₊ + 1
  have enough : 2*a ≤ k*ε := by
    rw [←div_le_iff₀ he]
    exact (Nat.le_ceil _).trans (by unfold k; gcongr; omega)
  let q := 4*D*k*(B+1)+1
  refine ⟨q*q,by unfold q; positivity,Family.binary_tax ?_ he enough⟩
  simpa using Family.square_count 1 k D B one_pos

abbrev tprice (P : PPrice K G) (s : Finset Plane) (J : Type) [Finite J] :=
  P.seen (letter s J) (1:J → K)

theorem charge_polynomial (hs : s.Nonempty) {T u : E → K} (live : V.expand T ≠ 0)
    (out : V.expand (fun x => T x * u x) ≠ 0)
    (deg : ∀ x, (polynomial c w x).natDegree ≤ d)
    (val : ∀ x, (polynomial c w x).coeff d = u x)
    (hold : ∀ i, ∃ p ∈ s, ∀ k, V.Has p (w i k))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in G, P.seen V (fun x => T x * u x) a ≤
      P.seen V T a + tprice P s J a + ε := by
  let := Fintype.ofFinite E
  let B := Finset.univ.sup fun z : I × J × E => w z.1 z.2.1 z.2.2
  have width (i j x) : w i j x ≤ B := Finset.le_sup (f:=fun z : I × J × E =>
      w z.1 z.2.1 z.2.2) (Finset.mem_univ (i,j,x))
  let S := insert (0:Plane) (V.finite_supp.toFinset)
  have sn : S.Nonempty := Finset.insert_nonempty ..
  obtain ⟨n,hn,hfee⟩ := affordable P S B (Fintype.card I) he
  let W := V.pow n
  let J' := (letter s J).pow n
  let C := P.view (W.prod J') (tmul (tpow T n) (tpow (1:J → K) n))
  let F := fun t : I → Fin (n*B+1) => W.expand (part T c w d t)
  have supp : W.layout.supp ⊆ S := by
    rw [View.supp_layout]
    exact (V.supp_pow _).trans (fun p h => Finset.mem_insert_of_mem (by simpa using h))
  have combined := P.laws.combine sn W.layout supp C F (fun t =>
      P.view_ires (trivAV_ultra K) (locality hs T c d hold t))
  have eq : ∑ t, F t = W.expand (tpow (fun x => T x*u x) n) := by
    rw [←pieces T deg val width,View.expand_sum]
  filter_upwards [combined,P.view_prod (trivAV_ultra K) W J' (tpow T n) (tpow (1:J → K) n),
     P.view_pow (trivAV_ultra K) V T live n,
     P.view_pow (trivAV_ultra K) _ _ out n,
     P.view_pow (trivAV_ultra K) _ _ (letter_live K J hs) n] with a fee prod lhs rhs shared
  simp only [eq,Fintype.card_fun,Fintype.card_fin] at fee
  change P.view W (tpow _ n) a ≤ C a + _ at fee
  unfold C at fee
  rw [prod] at fee
  unfold W J' at fee
  rw [lhs,rhs,shared,←WithBot.coe_add,←WithBot.coe_add,WithBot.coe_le_coe] at fee
  unfold tprice
  rw [←mul_le_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast hn)]
  linarith only [fee,hfee]

end PlanarPrice
end
