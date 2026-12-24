import RH.Tensor.Planar.PatchStraighten
import Mathlib.Tactic.Ring

/-! The count of disk tables after replacement. A fixed list of r alternatives is
used at every replacement. Work with r^D ≤ 2^k, so that no rounding
or divisibility condition on k is needed for this argument. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon

/-- A tree of height at most h, with at most P digit choices at a leaf.
The last argument counts all the tables, allowing repetitions. -/
inductive TableCount (r P : ℕ) : ℕ → ℕ → Prop where
  | leaf {h b} (bound : b ≤ P) : TableCount r P h b
  | fork {h} (sizes : Fin r → ℕ) (children : ∀ i, TableCount r P h (sizes i)) :
      TableCount r P (h+1) (∑ i, sizes i)

theorem TableCount.bound {r P h b : ℕ} (hr : 0 < r) (t : TableCount r P h b) :
    b ≤ r^h * P := by
  induction t with
  | @leaf h b hP =>
    exact hP.trans (Nat.le_mul_of_pos_left _ (pow_pos hr h))
  | @fork h sizes children ih =>
    calc
      _ ≤ ∑ _i : Fin r, r^h * P := Finset.sum_le_sum fun i _ => ih i
      _ = _ := by simp [pow_succ', mul_assoc]

/-- D-th powers express the cost of branching exactly. The polynomial
factor includes both the digit positions and the final 2m+1 positions. -/
theorem TableCount.with_positions {r P h b a D k w : ℕ} (t : TableCount r P h b)
    (hr : 0 < r) (hD : 0 < D) (branch : r^D ≤ 2^k)
    (leaves : (P*a)^D ≤ 2^w) (cost : h*k+w ≤ w*D) :
    b*a ≤ 2^w := by
  apply le_of_pow_le_pow_left₀ (n:=D) hD.ne' (by positivity)
  calc
    _ ≤ (r^h*P*a)^D := Nat.pow_le_pow_left (Nat.mul_le_mul_right a (t.bound hr)) _
    _ = (r^D)^h * (P*a)^D := by rw [mul_assoc, mul_pow, ← pow_mul, Nat.mul_comm h D, pow_mul]
    _ ≤ (2^k)^h * 2^w := Nat.mul_le_mul (Nat.pow_le_pow_left branch _) leaves
    _ = 2^(h*k+w) := by rw [← pow_mul, Nat.mul_comm k h, pow_add]
    _ ≤ (2^w)^D := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) cost

/-- A sufficient width for all s ≤ N. N is the number N₀ of boundary
marks, C the vertex bound K, and A the constant J in the disk count. -/
def digitWidth (N C A : ℕ) : ℕ :=
  powerCap (C+depthBound N+2*A) ((2*N+1)*branchDenom N)

theorem count_disk_tables {N C A s w k r b : ℕ} (hs : s ≤ N)
    (hw : digitWidth N C A ≤ w) (size : (N*N+2)*k ≤ w)
    (hr : 0 < r) (branch : r^(branchDenom N) ≤ 2^k)
    (tree : TableCount r (((C+depthBound N)*w+1)^(2*s-1)) (depthBound N) b) :
    b*(2*(A*w)+1) ≤ 2^w := by
  have hD : 0 < branchDenom N := by unfold branchDenom; omega
  apply tree.with_positions hr hD branch
  · let x := w*(C+depthBound N+2*A)+1
    have pos : 0 < x := Nat.succ_pos _
    have h1 : (C+depthBound N)*w+1 ≤ x := by
      rw [mul_comm]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have h2 : 2*(A*w)+1 ≤ x := by
      rw [← mul_assoc, mul_comm (2*A)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have h3 : ((C+depthBound N)*w+1)^(2*s-1)*(2*(A*w)+1) ≤ x^(2*N+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans
        (Nat.pow_le_pow_right pos (by omega))) h2
    apply (Nat.pow_le_pow_left h3 _).trans
    rw [← pow_mul]
    exact (powerCap_bound hw).2
  · have hk : k ≤ w :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < N*N+2)).trans size
    unfold depthBound branchDenom
    calc
      _ = energyFactor N * ((N*N+2)*k) + k + w := by ring
      _ ≤ energyFactor N*w + w + w :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ size) hk) _
      _ ≤ w*(2*energyFactor N+2) := by
        rw [mul_add, ← mul_assoc, mul_comm (w*2)]
        nlinarith only [Nat.zero_le (energyFactor N*w)]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Polygon
