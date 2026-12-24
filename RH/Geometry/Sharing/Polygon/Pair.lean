module
public import RH.Geometry.Sharing.Polygon.Duplicate
public import RH.Coefficients.Grading.SectorFamilyPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First compare a finite block. The additive error is independent of the
alphabet size, so encoding an entire word leaves the triangle increment. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice

variable {E K : Type} [Field K] [Finite E] {V : View Plane E}
    {Ω : Type*} {G : Filter Ω} (P : PPrice K G) {a b c : Plane}
    {m : ℕ} [NeZero m] {T : E → K}

def loss (a b c : Plane) : ℝ := perim3 a b c * log 4 + dist c a * log 2 + 4

lemma finite_pair (cal : P.Calibrated) (h : E → Fin m)
    (ha : V.Has a h) (hb : V.Has b h) (c : Plane)
    (nz : V.expand T ≠ 0) :
    ∀ᶠ w in G, P.seen (V ⊔ View.copy c h) T w ≤
      P.seen V T w + (perim3 a b c - dist a b)*log m + loss a b c := by
  let T' := tmul T (1: Cards m → K)
  let W := slots V a b c m
  have hnew : (V ⊔ View.copy c h).expand T ≠ 0 :=
    live (View.ires_mono (⊤ : Subring K) T le_sup_left) nz
  have l := letter_live K (Fin m) (Finset.insert_nonempty a {b})
  have hz := both hnew l
  have r : W.IRes (Family.disc (trivAV_ultra K)) (select T' (keep h))
      ((V ⊔ View.copy c h).prod (letter {a,b} (Fin m))) (tmul T 1) :=
    saved h a b c T
  have ht : W.expand T' ≠ 0 := by
    refine both nz ?_
    apply mt ((layout a b c m).separates_view.expand_eq_zero _).mp
    exact one_ne_zero
  have give : V.IRes (Family.disc (trivAV_ultra K)) T W T' := by
    have p := View.ires_append (V:=V) (L:=layout a b c m) T
      (View.pure_const _ (1: Family.disc (trivAV_ultra K)))
    exact p
  have hs : ({a,b,c}:Finset Plane).Nonempty := Finset.insert_nonempty ..
  have fp := integer_test P hs (digits h) (cost h) ht (live r hz)
    (steps h ha hb c) (b:=aim m) (L:=4*m)
    (by unfold aim; have := NeZero.ne m;omega)
    (fun x => by simp [digits,Fin.sum_univ_succ];omega)
    (fun x e => by rw [gap h x e];exact sq_nonneg _) (accept h) zero_lt_one
  filter_upwards [fp,price_mono P give ht,price_mono P r hz,price_prod P hnew l,
    triangle P cal a b c (4*m), wire P cal a b (Fin m) zero_lt_one]
      with w upper old read prod bound cost
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by exact_mod_cast NeZero.ne m)] at bound
  rw [Nat.card_fin] at cost
  unfold tprice at *
  unfold loss
  linarith only [upper,old,read,prod,bound,(abs_le.mp cost).1]

lemma pow_ne (nz : V.expand T ≠ 0) (n : ℕ) : (V.pow n).expand (tpow T n) ≠ 0 := by
  have eq : (V.layout.pow n).view.comap (fun x i => V.encode (x i)) = V.pow n := by
    ext; simp [Layout.pow]
  apply before (View.ires_of_expand (⊤ : Subring K) _ _ _ eq.le)
  unfold tpow
  rw [View.push_tpi]
  exact tpow_ne_zero nz n

theorem pair (cal : P.Calibrated) {X : Type} [Finite X] [Nonempty X] (h : E → X)
    (ha : V.Has a h) (hb : V.Has b h) (c : Plane)
    (nz : V.expand T ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, P.seen (V ⊔ View.copy c h) T w ≤
      P.seen V T w + (perim3 a b c - dist a b)*log (Nat.card X) + δ := by
  let n := ⌊loss a b c/δ⌋₊ + 1
  have hn : loss a b c < (n:ℝ)*δ :=
    (div_lt_iff₀ hd).mp (by simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (loss a b c/δ))
  let m := Nat.card X ^ n
  have mpos : 0 < m := pow_pos Nat.card_pos n
  have : NeZero m := ⟨mpos.ne'⟩
  let e : (Fin n → X) ≃ Fin m :=
    (Finite.equivFin (Fin n → X)).trans (finCongr (by rw [Nat.card_fun,Nat.card_fin]))
  let g (x : Fin n → E) := e (h ∘ x)
  have take (p) (t : V.Has p h) : (V.pow n).Has p g :=
    fun _ _ hr => congrArg e (funext fun j => t (hr j))
  have same : V.pow n ⊔ View.copy c g = (V ⊔ View.copy c h).pow n := by
    ext p x y
    change ((∀ j, V.rel p (x j) (y j)) ∧ (p=c → e (h ∘ x) = e (h ∘ y))) ↔
      ∀ j, V.rel p (x j) (y j) ∧ (p=c → h (x j)=h (y j))
    exact ⟨fun q j => ⟨q.1 j,fun d => congrFun (e.injective (q.2 d)) j⟩,
      fun q => ⟨fun j => (q j).1,fun d => congrArg e (funext fun j => (q j).2 d)⟩⟩
  have out := live (View.ires_mono (⊤ : Subring K) (V:=V ⊔ View.copy c h) T le_sup_left) nz
  filter_upwards [finite_pair P cal g (take a ha) (take b hb) c (pow_ne nz n),
    P.view_pow (trivAV_ultra K) V T nz n,
    P.view_pow (trivAV_ultra K) _ _ out n] with w bound old final
  rw [P.view_live _ _ (pow_ne nz n),WithBot.coe_eq_coe] at old
  rw [P.view_live _ _ (pow_ne out n),WithBot.coe_eq_coe] at final
  rw [same,old,final,show m=Nat.card X^n from rfl,Nat.cast_pow,log_pow] at bound
  rw [←mul_le_mul_iff_right₀ (show (0:ℝ)<n by unfold n; positivity)]
  linarith only [hn,bound]

end PlanarPrice
end
