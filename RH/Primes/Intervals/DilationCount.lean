module
public import RH.Primes.Intervals.DilationHit

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DilationGrid
open Finset

private lemma extra {m x : ℕ} (hm : 2 ≤ m) {d : ℕ} (hx : x ≤ m^d) : x+1 ≤ m^(d+1) := by
  rw [pow_succ]
  have hp : 0 < m^d := pow_pos (by omega) _
  have ht := Nat.mul_le_mul_left (m^d) hm
  omega

lemma gaps_card (E : Finset ℚ) : (gaps E).card ≤ E.card := by
  unfold gaps
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => (1:ℕ)) ?_).trans (by simp)
  intro x _
  split <;> simp

/-- Count the choices *before* admitting any single shift. -/
theorem count_cells {m b A : ℕ} (q : ℕ) (hm : 2 ≤ m) (hb : b ≤ m)
    (hlarge : b^104 ≤ m) (hA : A ≤ m) : (net A q b m).card ≤ m^12 := by
  have hp : 0 < m := by omega
  have e : b^2*A+1 ≤ m^(3+1) := extra hm (by rw [show m^3=m^2*m by ring]; gcongr)
  have i : m^2*b^104+1 ≤ m^(3+1) :=
    extra hm (by rw [show m^3=m^2*m by ring]; gcongr)
  have k : (Icc (-(b:ℤ)) (b:ℤ)).card ≤ m^(2+1) := by
    rw [Int.card_Icc]
    have eq : ((b:ℤ)+1- -b).toNat = b+b+1 := by omega
    rw [eq]
    exact extra hm (by nlinarith)
  have p : (Icc 1 (m^2*b^100*b^2)).card ≤ m^3 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel, mul_assoc, ← pow_add]
    have h : b^102 ≤ m := by
      by_cases h : b = 0
      · simp [h]
      exact (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 102 ≤ 104)).trans hlarge
    rw [show m^3=m^2*m by ring]
    gcongr
  have two (x y : ℚ) : ({x,y} : Finset ℚ).card ≤ m :=
    (card_insert_le _ _).trans (by simpa using hm)
  have E : (ends A q b m).card ≤ m^12 := by
    unfold ends
    dsimp only
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp only [card_product, card_range]
    apply (Nat.add_le_add (Nat.mul_le_mul e (two _ _))
      (Nat.mul_le_mul (Nat.mul_le_mul i k) (Nat.mul_le_mul p (two _ _)))).trans
    rw [show m^(3+1) * m = m^5 by ring,show m^(3+1)*m^(2+1)*(m^3*m)=m^11 by ring]
    have he := Nat.pow_le_pow_right hp (by decide : 5 ≤ 11)
    rw [show m^12=m^11*m by ring]
    linarith only [he, Nat.mul_le_mul_left (m^11) hm]
  exact (gaps_card _).trans E

theorem count {m b A : ℕ} (q : ℕ) (hm : 2 ≤ m) (hb : b ≤ m)
    (hlarge : b^104 ≤ m) (hA : A ≤ m) : (net A q b m).card ≤ m^24 :=
  (count_cells q hm hb hlarge hA).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 12 ≤ 24))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DilationGrid
