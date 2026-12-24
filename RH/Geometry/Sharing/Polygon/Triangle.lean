module
public import RH.Geometry.Sharing.Polygon.Prices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three independent edges are labelled i,j,k. Select k=i+j using
the three summands of a square. Every vertex recovers both i and j. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope PriceDescent Window
open Filter Topology Real
open scoped Classical RealInnerProductSpace
namespace PlanarPrice

variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω} (P : PPrice K G)
  {m : ℕ} [NeZero m]
abbrev Box (m : ℕ) := (Fin m × Fin m) × Fin (2*m)

def faces (m : ℕ) (a b c : Plane) : View Plane (Box m) :=
  ((letter {a,b} (Fin m)).prod (letter {b,c} (Fin m))).prod (letter {c,a} (Fin (2*m)))

def addPair (x : Fin m × Fin m) : Box m :=
  (x,⟨x.1.val+x.2.val,by omega⟩)

def weights (i : Fin 3) (x : Box m) : ℤ :=
  let h : ℤ := x.1.1.val
  let j : ℤ := x.1.2.val
  let k : ℤ := x.2.val
  ![h^2-2*h*k,j^2+2*j*h,k^2-2*k*j] i

omit [NeZero m] in
lemma weight_total (x : Box m) :
    (∑ i,weights i x) = ((x.1.1.val:ℤ)+x.1.2.val-x.2.val)^2 := by
  simp [weights,Fin.sum_univ_succ];ring

omit [NeZero m] in
lemma weights_at (a b c : Plane) (i : Fin 3) :
    ∃ p ∈ ({a,b,c} : Finset Plane), (faces m a b c).Has p (weights i) := by
  fin_cases i
  · refine ⟨a,by simp,fun x y e => ?_⟩
    have l : x.1.1=y.1.1 := e.1.1 (by simp)
    have h : x.2=y.2 := e.2 (by simp)
    simp [weights,l,h]
  · refine ⟨b,by simp,fun x y e => ?_⟩
    have l : x.1.1=y.1.1 := e.1.1 (by simp)
    have h : x.1.2=y.1.2 := e.1.2 (by simp)
    simp [weights,l,h]
  refine ⟨c,by simp,fun x y e => ?_⟩
  have l : x.1.2=y.1.2 := e.1.2 (by simp)
  have h : x.2=y.2 := e.2 (by simp)
  simp [weights,l,h]

omit [NeZero m] in
lemma decode (a b c : Plane) :
    (letter {a,b,c} (Fin m)).prod (letter {a,b,c} (Fin m)) ≤
       (faces m a b c).comap addPair := by
  intro p x y h
  change (faces m a b c).rel p (addPair x) (addPair y) at h
  have l (e : p ∈ ({a,b} : Finset Plane)) : x.1=y.1 := h.1.1 e
  have r (e : p ∈ ({b,c} : Finset Plane)) : x.2=y.2 := h.1.2 e
  have t (e : p ∈ ({c,a} : Finset Plane)) :
      x.1.val + x.2.val = y.1.val + y.2.val := congrArg Fin.val (h.2 e)
  have all (e : p ∈ ({a,b,c} : Finset Plane)) : x = y := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · have hx := l (by simp)
      have hh := t (by simp)
      exact Prod.ext hx (by omega)
    · exact Prod.ext (l (by simp)) (r (by simp))
    · have hx := r (by simp)
      have hh := t (by simp)
      exact Prod.ext (by omega) hx
  exact ⟨fun e => congrArg Prod.fst (all e),fun e => congrArg Prod.snd (all e)⟩

theorem triangle (cal : P.Calibrated) (a b c : Plane) (m : ℕ) [NeZero m] :
    ∀ᶠ w in G, tprice P {a,b,c} (Fin m) w ≤
      perim3 a b c * log m + dist c a * log 2 + 2 := by
  let t : Finset Plane := {a,b,c}
  have ht : t.Nonempty := Finset.insert_nonempty ..
  let J := Fin m
  let H := Fin (2*m)
  have la := letter_live K J (Finset.insert_nonempty b {c})
  have lb := letter_live K J (Finset.insert_nonempty a {b})
  have lc := letter_live K H (Finset.insert_nonempty c {a})
  have ls := letter_live K J ht
  let T := tmul (tmul (1:J → K) (1:J → K)) (1:H → K)
  have lt : (faces m a b c).expand T ≠ 0 := both (both lb la) lc
  let R := (letter t J).prod (letter t J)
  let good (x : Box m) := x.1.1.val+x.1.2.val=x.2.val
  have h : (faces m a b c).IRes (Family.disc (trivAV_ultra K))
      (select T good) R (tmul (1:J → K) (1:J → K)) := by
    refine encode (l:=addPair) (fun _ _ h => congrArg Prod.fst h) ?_ (decode a b c) ?_
    · intro x
      exact ⟨fun e => ⟨x.1,Prod.ext rfl (Fin.ext e)⟩,
        by rintro ⟨y,rfl⟩; exact rfl⟩
    intro x; simp [T,tmul]
  have hi := both ls ls
  have f := integer_test P ht (fun (_:Fin 3) (_:Box m) => 0) weights lt
    (live h hi) (fun i => (weights_at a b c i).imp fun p u =>
      ⟨u.1,View.has_const _ _ _,u.2⟩)
    (by decide : (0:ℕ)<1) (by simp)
    (fun x _ => by rw [weight_total];exact sq_nonneg _)
    (fun x => by rw [weight_total];simp [good,sub_eq_zero];omega)
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [f, price_mono P h hi, price_prod P ls ls, one_letter P ht,
    price_prod P lb la, price_prod P (both lb la) lc,
    wire P cal a b J zero_lt_one, wire P cal b c J zero_lt_one,
    wire P cal c a H zero_lt_one] with w h₁ h₂ h₃ h₄ h₅ h₆ c₁ c₂ c₃
  unfold tprice at *
  simp only [R,T,faces,t,J,H,Nat.card_fin,Nat.cast_mul,Nat.cast_ofNat, log_mul
    (show (2:ℝ)≠0 by norm_num) (show (m:ℝ)≠0 by exact_mod_cast (NeZero.ne m))] at *
  have l0 := mul_nonneg (dist_nonneg (x:=c) (y:=a)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold perim3
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,(abs_le.mp c₁).2,(abs_le.mp c₂).2,(abs_le.mp c₃).2,l0]

end PlanarPrice
end
