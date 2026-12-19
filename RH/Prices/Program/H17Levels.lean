module
public import RH.Prices.Program.H17Closed
public import RH.Prices.Program.H17Credit
public import RH.Prices.Rules.TensorHeight

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

namespace Plan
variable {K : Subfield ℂ} [NumberField K]

/-- Both the local correction and the height comparison use the same
coordinates on the finite support of the original table. -/
abbrev Candidate (x : Leaf K) := (Fin x.power → x.X) → K
abbrev budget (x : Leaf K) := x.J

def cheapAt (x : Leaf K) (p : Depth.Money K) (U : Candidate x) :=
  U ≠ 0 → Depth.height (Raw.of ((x.L.map (returnTo x.y)).pow x.power) U).obj p ≤
    (x.power:ℝ)*(Depth.height x.current p - 1/(budget x:ℝ))

lemma powered (x : Leaf K) (n : ℕ) :
    (x.current)^n = (Raw.of ((x.L.map (returnTo x.y)).pow n) (tpow x.T n)).obj := by
  let := Fintype.ofFinite x.X
  exact ((Raw.of (x.L.map (returnTo x.y)) x.T).power_obj n).symm

def factor (x : Leaf K) : Obj K Plane :=
  Obj.map (Subtype.val : x.S → Plane) (x.current ^ x.power)

lemma live_factor (x : Leaf K) : factor x ≠ 0 :=
  (Obj.map_eq_zero _ _).not.mpr (pow_ne_zero _ (mt Raw.obj_zero.mp x.live))

variable [base : PrimeBase K]
variable {T : Obj K Plane} (t : Card (ShortFit.allowedKit K) T) (nz : T ≠ 0)
  (Y : Raw K Plane) (x : Leaf K)

set_option maxHeartbeats 500000 in
def height (out : T = factor x * Y.obj) (k : x.s → ℕ)
    (cap : ∀ v, k v ≤ x.limit)
    (U : x.s → (Fin x.power → x.X) → K)
    (dep : ∀ (v : x.s) (y), v.val.abv ((tpow x.T x.power - U v) y) <
      (2:ℝ)^((1:ℤ)-k v)) :
    Plan fun p => p T ≤ t.value + 1/64 →
      (∀ v : x.s, cheapAt x p (U v)) →
      (∑ v, k v) < x.limit := by
  let n := x.power
  let B := x.bitsPerEntry
  let J := x.J
  have hj : 0 < J := x.positive
  have hi : IntegralEntries x.T := fun i => IntegerEntry.integral ⟨x.z i,x.integer i⟩
  let row : Rows K := ⟨x.s,base⟩
  have hn : threshold x.M B J
      (x.s.card + 1) J ≤ n :=
    Nat.le_succ_of_le (le_max_left _ _)
  obtain ⟨hlen,space⟩ := Certified.FiniteInput.room (K:=K) (D:=x.M) (B:=B) (n:=n) hj hn
  let codes := levels (K:=K) k (archBits (Charges.mass x.z) n) (HeightCount.fee x.M B J)
  by_cases pay : 0 < ledger codes
  · exact simple fun _ _ _ => by_bits (K:=K) k space pay
  let := Fintype.ofFinite x.X
  let f : x.S → Plane := Subtype.val
  let g := returnTo x.y
  have size : (∑ i, dist (f i) 0) ≤ (x.M:ℝ) := by simpa [f] using x.box
  let error := fun v : x.s => tpow x.T n - U v
  have clears : Clears codes (HeightCount.fee x.M B J) (n*B) (tpow x.T n) error :=
    ready (K:=K) x.z x.integer k _ (fun v => (cap v).trans x.limit_le) error dep
  let L := x.L.map g
  let R := (Raw.of (L.pow n) (tpow x.T n)).obj
  have eq : x.current ^ n = R := powered x n
  have live : x.current ≠ 0 := mt Raw.obj_zero.mp x.live
  have split : T = Obj.map f R * Y.obj := by rw [←eq]; exact out
  have on : R ≠ 0 := eq ▸ pow_ne_zero _ live
  obtain ⟨hr,hF,hrest⟩ := caps_margin (B:=B) hj hlen
  let no := exclude t nz Y f (L.pow n) (tpow x.T n) split on (hi.pow n)
    codes (le_of_not_gt pay) (slopeQ J B) hr.le x.M _ _ hF error clears size
  refine (no.both (power (Obj.map f x.current) n)).thenDo fun p h bound small => ?_
  exfalso
  apply h.1 bound
  intro w
  cases w with
  | inr σ =>
    exact fun a => (a (Raw.obj_zero.mpr (by simp [errors]))).elim
  | inl v =>
    simp only [errors,Sum.elim_inl,error,sub_sub_cancel]
    intro a
    have low := small v (fun bad => a (Raw.obj_zero.mpr bad))
    change p (Obj.map f (Raw.of (L.pow n) (U v)).obj) + 22 +
      (slopeQ J B:ℝ)*(↑(n*B:ℕ):ℝ) + x.M ≤ p (Obj.map f R)
    rw [← eq,map_pow,h.2 ((Obj.map_eq_zero _ _).not.mpr live)]
    have short : p (Obj.map f (Raw.of (L.pow n) (U v)).obj) ≤
        n * (p (Obj.map f x.current) - 1/(J:ℝ)/Real.log 2) := by
      apply le_of_mul_le_mul_right _ HeightCount.log_pos
      rw [mul_assoc,sub_mul,div_mul_cancel₀ _ HeightCount.log_pos.ne']
      exact low
    linarith only [hrest,short]

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
