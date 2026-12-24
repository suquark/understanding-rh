module
public import RH.Tensor.Repeat.Side
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace TensorBlocks.Side

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Diagonal Crossing Square Finset
open scoped Classical
variable {D R n k : ℕ}

/-- The four-site test with the exact count and height from the paper. -/
def Passes (D R n : ℕ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → Term n), m^D ≤ 2^n ∧ (∀ i, Patch.EntryBits (t i) 0) ∧
    ∀ f : I n → ℤ, (∀ i, |f i| ≤ 2^(R*n)) →
      (∀ j, f ⬝ᵥ row (t j) = 0) → f ⬝ᵥ Y = 0

lemma multiple (hd : 0 < D) (hn : 0 < n)
    (p : Passes (4*D) (32*D*(R+9)+6) n) (hk : 0 < k) :
    Passes D R (k*n) := by
  obtain ⟨m,t,cb,bits,test⟩ := p
  have hsize (j : Fin m) (x : I n) : |row (t j) x| ≤ 2^(4*n) :=
    (row_bound (bits j) x).trans (pow_le_pow_right₀ (by decide) (by omega))
  have hlarge : large 4 R D = 32*D*(R+9)+6 := by unfold large; ring
  rw [←hlarge] at test
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨W,hW,ok,pass⟩ := repeat_products 4 R D n (by decide) hd hn Y
    (fun j => row (t j)) (card_corner n).le hsize (by simpa using cb) test (Fin k)
  rw [Fintype.card_fin] at hW
  simp only [Fintype.card_fin,mul_assoc] at pass
  let g := cutI k n
  have realize (v : ↥W) : IsRow (v.val ∘ g) := by
    obtain ⟨s,_,z,y,eq⟩ := ok _ v.property
    rw [eq]
    apply join
    intro i
    by_cases hi : i ∈ s
    · rw [mix,ite_eq_left hi]
      exact point _
    · rw [mix,ite_eq_right hi]
      exact ⟨_,bits (y i),rfl⟩
  let u := W.equivFin.symm
  choose t' bt et using fun i : Fin W.card => realize (u i)
  refine ⟨_,t',hW,bt,?_⟩
  intro f hf van
  have re (v : (Fin k → I n) → ℤ) : f ⬝ᵥ (v ∘ g) = (f ∘ g.symm) ⬝ᵥ v := by
    unfold dotProduct
    exact Fintype.sum_equiv g _ _ fun _ => by simp
  have hy : (Y : I (k*n) → ℤ) = word (fun _ : Fin k => (Y : I n → ℤ)) ∘ g := funext cutY
  rw [hy,re]
  apply pass _ fun x => hf _
  intro v hv
  let w : ↥W := ⟨v,hv⟩
  have e := van (u.symm w)
  rw [et, u.apply_symm_apply, re] at e
  exact e

lemma native (hd : 0 < D) (div : D ∣ n) (p : Passes D (R+R+8) n) :
    Test D R n := by
  obtain ⟨m,t,cb,bits,test⟩ := p
  refine ⟨m,t,?_,bits,?_⟩
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp
    rw [← pow_mul,Nat.div_mul_cancel div]
    exact cb
  · intro f hf
    exact test f (fun x => by exact_mod_cast hf x)

/-- Failure on each stride rules out a single success after fixed changes of constants. -/
lemma from_failures (hd : 0 < D) (bad : Failures D R) (hn : 0 < n) :
    ¬ Passes (4*D) (32*D*((R+R+8)+9)+6) n := by
  intro h
  obtain ⟨a,ha,never⟩ := bad n hn 1
  have hk : 0 < D*a := Nat.mul_pos hd ha
  have p := multiple hd hn h hk
  rw [show D*a*n = D*n*a by ring] at p
  exact never (native hd (by rw [mul_assoc]; exact dvd_mul_right ..) p)

/-- A height parameter encoded in the convention 2r+8 of the integer
test. The actual exponent multiplier is 32D(2R+8+9)+6. -/
def rate (D R : ℕ) := 16*D*(R+R+8+9)-1

theorem height_eq (hd : 0 < D) (r : ℕ) :
    rate D r + rate D r + 8 = 32*D*(r+r+8+9)+6 := by
  unfold rate
  have h : 0 < 16*D*(r+r+8+9) := by positivity
  rw [show 32*D*(r+r+8+9) = 2*(16*D*(r+r+8+9)) by ring]
  omega

theorem never (hd : 0 < D) (bad : Failures D R) (hn : 0 < n) :
    ¬ Passes (4*D) (rate D R+rate D R+8) n := by
  rw [height_eq hd R]
  exact from_failures hd bad hn

theorem on_multiples (hd : 0 < D) (all : ∀ n : ℕ, 0 < n → ¬ Passes D (R+R+8) n) :
    Failures D R := by
  intro step hp start
  refine ⟨start+1, Nat.le_succ _, ?_⟩
  rintro ⟨m,t,card,bits,test⟩
  apply all (D*step*(start+1)) (by positivity)
  refine ⟨m,t,?_,bits,?_⟩
  · have hx := Nat.pow_le_pow_left card D
    rw [← pow_mul] at hx
    exact hx.trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
  · intro f hf
    exact test f (fun i => by exact_mod_cast hf i)

end TensorBlocks.Side
