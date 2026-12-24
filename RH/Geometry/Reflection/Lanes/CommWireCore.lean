import RH.Geometry.Reflection.Lanes.DirectRows
import Mathlib.Data.Sym.Card

/-! A row product is symmetric. Index its shifts by unordered pairs,
including the diagonal. Two copies per symmetric matrix accommodate the
half-sized row set. Further multiples repeat this list of blocks. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis TensorRate Reflection.Mirror
open PriceDescent.Window Filter Real LocalMirror.IceLane Twist
open UniformDigits.BinaryInitial
open scoped Classical
noncomputable section
namespace BinaryExplicit.DirectList

def symmetric (X : Type) : AddSubgroup (X → X → K) where
  carrier := {a | ∀ x y, a x y = a y x}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} ha hb x y => congrArg₂ (· + ·) (ha x y) (hb x y)
  neg_mem' := fun {_} ha x y => congrArg Neg.neg (ha x y)

theorem symmetric_order (d : ℕ) :
    Nat.card ↥(symmetric (Fin d)) = 2 ^ ((d+1).choose 2) := by
  have e : ↥(symmetric (Fin d)) ≃ (Sym2 (Fin d) → K) := Sym2.lift
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,
    Sym2.card,Fintype.card_fin]

variable {Ω : Type*} {G : Filter Ω}

theorem symmetric_wire (J : Ice G K) {E : ℝ} (he : 0 < E)
    {d : ℕ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) (hdiv : 2^((d+1).choose 2+d) ∣ n)
    {M : ℝ} (hu : M ≤ E) (pow : ∃ j : ℕ, d = 2^j) :
    ∀ᶠ u in G, 6*E*bits (Comm.H (Fin d)) + (M*bits (Fin d)+4*E) <
      J.score u (cv (E • tip) (axis E) (Comm.v (X:=Fin d))) →
      2*M < perLane J u n (spanWire K (controller E) (E • tip) (Fin 2)).obj := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have : Nonempty ↥(controller E) := ⟨⟨0,(controlled he).origin⟩⟩
  let H := symmetric (Fin d)
  let := Fintype.ofFinite H
  obtain ⟨k,rfl⟩ := hdiv
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  let P := Bool × Fin k
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let a : Fin d := ⟨0,hd⟩
  have low := short J he a H P (fun _ x y => mul_comm _ _)
  obtain ⟨j,eq⟩ := pow
  let W := (spanWire K (controller E) (E • tip) (Fin 2)).obj
  have fit : (W^(j+1)).Res (spanWire K (controller E) (E • tip) (Fin d ⊕ Fin d)).obj := by
    unfold W spanWire
    rw [Raw.edge_pow,Raw.edge_label,Raw.edge_label]
    apply Raw.label_le_bits
    rw [bits_le_iff,rpow_bits,Nat.cast_le,Fintype.card_sum,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,eq,pow_succ]
    omega
  have size : bits (Fin d) = (j:ℝ) := by simp [eq,bits_eq,Real.logb_pow]
  have count : Fintype.card (H × P) * Nat.card (Face a) = 2^((d+1).choose 2+d)*k := by
    have same : 2 * Nat.card (Face a) = 2^d := by
      rw [← face_card a]
      simp [Comm.H,Nat.card_eq_fintype_card]
    rw [Fintype.card_prod,← Nat.card_eq_fintype_card,symmetric_order,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,pow_add,← same]
    ring
  rw [count] at low
  let N := 2^((d+1).choose 2+d)*k
  filter_upwards [low,per_res J (N:=N) fit,per_pow J (N:=N) W (j+1)] with u h l p high
  rw [axis_width he] at h
  rw [size] at high
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ)≤(↑(j+1:ℕ):ℝ) by positivity)
  push_cast at p ⊢
  unfold W at p
  linarith only [h.trans (l.trans p),high,hu]

end BinaryExplicit.DirectList
