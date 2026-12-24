module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Projection.ResidueMetric
public import RH.Prices.Joint.Wire
import Mathlib.Tactic.Linarith

/-! One shared binary label suffices on each fixed finite support.
Its given upper bound pays the binary sum. Comparing powers with it
pays for common labels of any finite cardinality. These bounds need
no preassigned Euclidean distance. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window
open Filter Real ShortFit InsertRows
open Certified.Kit.LocalSheet.Dynamic
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Intrinsic
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)}

def natural (w : Obj K Plane → ℝ) (x : Live K Plane) : ℝ := log 2 * w x.val

abbrev common (K : Type) [Field K] (s : Finset Plane) (A : Type) [Finite A] :=
  (Raw.label K (Subtype.val : s → Plane) A).obj

variable (law : Sheet G id) (cap : InsertRows.Bounded G)

def width (s : Finset Plane) : ℝ := max 0 (cap (common K s (Fin 2))).choose

include cap in
theorem width_upper (s : Finset Plane) :
    ∀ᶠ w in G, w (common K s (Fin 2)) ≤ width cap s :=
  (cap _).choose_spec.mono fun _ h => h.trans (le_max_right ..)

include law cap in
theorem label_bound (s : Finset Plane) (A : Type) [Finite A] [Nonempty A]
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ w in G, log 2 * w (common K s A) ≤ width cap s * log (Nat.card A) + δ := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [width_upper cap s,label_close law cap (Subtype.val : s → Plane) A
    (div_pos hd pos)] with w hw he
  have close := (le_div_iff₀' pos).mp (abs_le.mp he).2
  have exactLabel : log 2 * (w (common K s (Fin 2)) * bits A) =
      w (common K s (Fin 2)) * log (Nat.card A) := by
    rw [bits,logb,mul_left_comm,mul_div_cancel₀ _ pos.ne']
  rw [mul_sub,exactLabel] at close
  have nn := log_nonneg (show (1:ℝ) ≤ Nat.card A by exact_mod_cast Nat.card_pos (α:=A))
  exact (sub_le_iff_le_add'.mp close).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hw nn) _)

include law cap in
theorem bit_bound (s : Finset Plane) :
    ∀ᶠ w in G, w (common K s Bool) ≤ width cap s := by
  have flip : (common K s (Fin 2)).Res (common K s Bool) :=
    Raw.label_le_bits K (Subtype.val : s → Plane) (by simp [bits])
  filter_upwards [law.res flip,width_upper cap s] with w le hw
  exact le.trans hw

include law cap in
theorem binary {Y : Type} [Finite Y] (s : Finset Plane)
    (L : Layout Plane Y) (sub : L.supp ⊆ s) (T U : Y → K)
    (nt : T ≠ 0) (nu : U ≠ 0) (nz : T+U ≠ 0) :
    ∀ᶠ w in G, natural w (Live.of L (T+U) nz) ≤
      max (natural w (Live.of L T nt)) (natural w (Live.of L U nu)) + width cap s * log 2 := by
  let t : Bool → Y → K := fun b => if b then T else U
  have sum : (∑ b,t b) = T+U := by rw [Fintype.sum_bool]; rfl
  let z := common K s Bool
  have hz : z ≠ 0 := Raw.label_ne _ _ _
  let y (b : Bool) := (Raw.of L (t b)).obj * z
  let m : Menu K Plane := ⟨Set.range y,Set.finite_range _,y true,Set.mem_range_self _,
    mul_ne_zero (Raw.obj_ne.mpr nt) hz⟩
  have alive : (Raw.of L (∑ b,t b)).obj ≠ 0 := Raw.obj_ne.mpr (sum ▸ nz)
  have hit := law.tx alive (.plus L t (Subtype.val : s → Plane)
    (by rw [Subtype.range_val];exact sub) m alive (fun _ => Set.mem_range_self _))
  filter_upwards [hit,bit_bound law cap s,
    law.mul (x:=(Raw.of L T).obj) (Raw.obj_ne.mpr nt) hz,
    law.mul (x:=(Raw.of L U).obj) (Raw.obj_ne.mpr nu) hz] with w res cost ht hu
  obtain ⟨_,⟨b,rfl⟩,e⟩ := res
  rw [sum] at e
  have le : w (Raw.of L (T+U)).obj ≤
      max (w (Raw.of L T).obj) (w (Raw.of L U).obj) + width cap s := by
    cases b
    · exact (e.trans_eq hu).trans (add_le_add (le_max_right ..) cost)
    · exact (e.trans_eq ht).trans (add_le_add (le_max_left ..) cost)
  have nn : 0 ≤ log 2 := log_nonneg (by norm_num)
  have a := mul_le_mul_of_nonneg_left le nn
  rw [mul_add,mul_max_of_nonneg _ _ nn,mul_comm _ (width cap s)] at a
  exact a

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Intrinsic
end
