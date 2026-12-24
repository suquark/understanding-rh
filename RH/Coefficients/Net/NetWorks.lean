module
public import RH.Coefficients.Net.NetMaximum
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Score
variable {Ω : Type*} {G : Filter Ω} {R K L I X Y Z : Type} [CommRing R] [Field K]
variable {p : ℕ} {T : Bose R L I} {S : Finset (Seed T p)}
variable {C : Tables G R K L p}
namespace Board
variable {B : Board C S X} {V : Board C S Y} {W : Board C S Z}
variable {i : X → Y} {j : Y → Z}

def Works (C : Tables G R K L p) (S : Finset (Seed T p))
    (n : ℕ) (x : Signal R L I) (f : PL) : Prop :=
  ∀ {X : Type} [Finite X] (B : Board C S X), ∀ ε : ℝ, 0 < ε →
    ∃ (Y : Type) (_ : Finite Y) (V : Board C S Y) (i : X → Y), More B V i ∧
    ∃ q, V.Bound x q (n * C.D.beta) f ε

namespace Works
variable {x y : Signal R L I} {n m : ℕ} {f g h : PL}

theorem raw [Fact p.Prime] (hx : Soft T x f) : Works C S n x f := by
  intro X _ B ε he
  exact ⟨_,_,B,id,.refl B,_,Bound.raw (mul_nonneg (Nat.cast_nonneg _) C.D.beta_pos.le) he.le hx⟩

theorem add (a : Works C S n x f) (b : Works C S n y g) :
    Works C S n (x+y) (f ⊓ g) := by
  intro X _ B ε he
  obtain ⟨V,_,W,i,h,q,t⟩ := a B ε he
  obtain ⟨Z,_,A,j,k,r,u⟩ := b W ε he
  exact ⟨_,_,A,_,h.trans k,_,(t.rename k).add u⟩

theorem sup (a : Works C S n x f) (b : Works C S n x g) :
    Works C S n x (f ⊔ g) := by
  intro X _ B ε he
  have small : 0 < ε/8 := by linarith only [he]
  obtain ⟨V,_,W,i,h,q,t⟩ := a B _ small
  obtain ⟨Z,_,A,j,k,r,u⟩ := b W _ small
  obtain ⟨_,_,D,_,lift,_,v⟩ := combine_bound he (t.rename k) u
  exact ⟨_,_,D,_,(h.trans k).trans lift,_,v⟩

theorem pair [Fact p.Prime] {w k : PL}
    (a : Works C S n x f) (b : Works C S m y g)
    (wx : Soft T x w) (zy : Soft T y k)
    (left : ∀ P Q, h (P+Q) ≤ f P + k Q)
    (right : ∀ P Q, h (P+Q) ≤ w P + g Q) :
    Works C S (n+m) (x*y) h := by
  intro X _ B ε he
  have d := half_pos he
  obtain ⟨V,_,W,i,h,q,t⟩ := a B _ d
  obtain ⟨Z,_,A,j,k,r,u⟩ := (b.sup (Works.raw zy)) W _ d
  refine ⟨_,_,A,_,h.trans k,Signal.rename j q * r,?_⟩
  rw [Nat.cast_add,add_mul]
  have v := Bound.joint (mul_nonneg (Nat.cast_nonneg _) C.D.beta_pos.le)
      (mul_nonneg (Nat.cast_nonneg _) C.D.beta_pos.le) d.le d.le
      (t.rename k) u wx zy left right
  rwa [add_halves] at v

end Works

variable [Finite I] [Fact p.Prime]

theorem works {x : Signal R L I} {n : ℕ} {f : PL}
    (r : Receipt.With S n x f) : Works C S n x f := by
  induction r with
  | read hx => exact Works.raw hx
  | two s hs =>
    intro X _ B ε he
    refine ⟨_,_,B,id,.refl B,Signal.var (B.U ⟨s,hs⟩),?_⟩
    rw [Nat.cast_one,one_mul]
    exact Bound.initial (Fact.out : p.Prime).pos ⟨s,hs⟩ he.le
  | add _ _ a b => exact a.add b
  | sup _ _ a b => exact a.sup b
  | mono _ h a =>
    intro X _ B ε he
    obtain ⟨_,_,W,i,hW,q,t⟩ := a B ε he
    exact ⟨_,_,W,i,hW,q,t.mono h le_rfl⟩
  | smul _ c a =>
    intro X _ B ε he
    obtain ⟨_,_,W,i,hW,q,t⟩ := a B ε he
    exact ⟨_,_,W,i,hW,_,t.smul c⟩
  | mul_profile _ hy h a =>
    intro X _ B ε he
    obtain ⟨_,_,W,i,hW,q,t⟩ := a B ε he
    exact ⟨_,_,W,i,hW,_,t.multiply hy h⟩
  | joint _ _ wx zy cap split a b =>
    intro X _ B ε he
    exact a.pair b wx zy cap split B ε he

end Board
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
