module
public import RH.Prices.Places.Family.JFamily
public import RH.Tensor.Cost.Sum
public import RH.Geometry.Sharing.Lanes.PaperWidth
public import RH.Tensor.Layout.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite list of products, restrictions and two-point prices
already gives an upper bound for any shared label. Only the final local
family needs a sum rule. In particular, its cost is not an input to the
proof of the label bound. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k : Type} [Field k] {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k Plane → ℝ}

def Ice.header (k : Type) [Field k] (s : Finset Plane) (A : Type) [Finite A] [Nonempty A] :
    Live k Plane :=
  ⟨(Raw.label k (Subtype.val : s → Plane) A).obj,
    mem_nonZeroDivisors_iff_ne_zero.mpr (Raw.label_ne k _ _)⟩

open Certified.Watch

def Wires (G : Filter Ω) (F : Ω → Live k Plane → ℝ) : Prop :=
  ∀ (x y : Plane) (A : Type) [Finite A] [Nonempty A] (δ : ℝ), 0 < δ →
    ∀ᶠ u in G, |F u (link k x y A) - dist x y * log (Nat.card A)| ≤ δ

def bitsAt (F : Ω → Live k Plane → ℝ) (u : Ω) (x : Obj k Plane) : ℝ :=
  if h : x = 0 then 0 else F u ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ / log 2

lemma bitsAt_live (u : Ω) {x : Obj k Plane} (h : x ≠ 0) :
    bitsAt F u x = F u ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ / log 2 :=
  dite_eq_right h

lemma read_wires
    (mul : ∀ x y, ∀ᶠ u in G, F u (x*y) = F u x + F u y)
    (res : ∀ {x y : Live k Plane}, x.val.Res y.val → ∀ᶠ u in G, F u y ≤ F u x)
    (edges : Wires G F) : Width.Reading (G.map (bitsAt F)) where
  res := by
    intro x y h
    apply eventually_map.mpr
    have ln : 0 < log 2 := log_pos (by norm_num)
    by_cases hy : y = 0
    · rw [hy]
      by_cases hx : x = 0
      · rw [hx]
        exact Eventually.of_forall fun _ => le_rfl
      let a : Live k Plane := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩
      filter_upwards [mul 1 1,res (x:=a) (y:=1) (Obj.Res.one hx)] with u one nn
      rw [one_mul] at one
      rw [bitsAt_live u hx,show bitsAt F u 0 = 0 from dite_eq_left rfl]
      exact div_nonneg ((show 0 = F u 1 by linarith only [one]).le.trans nn) ln.le
    let a : Live k Plane := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr (h.ne hy)⟩
    let b : Live k Plane := ⟨y,mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
    filter_upwards [res (x:=a) (y:=b) h] with u eq
    rw [bitsAt_live u (h.ne hy),bitsAt_live u hy]
    exact div_le_div_of_nonneg_right eq ln.le
  mul := by
    intro x y hx hy
    apply eventually_map.mpr
    let a : Live k Plane := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩
    let b : Live k Plane := ⟨y,mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
    filter_upwards [mul a b] with u eq
    rw [bitsAt_live u (mul_ne_zero hx hy),bitsAt_live u hx,bitsAt_live u hy,← add_div]
    exact congrArg (· / log 2) eq
  wire a b A _ _ δ hd := by
    apply eventually_map.mpr
    filter_upwards [edges a b A δ hd] with u e
    rw [bitsAt_live u (Raw.edge_ne k a b A),div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']
    exact e

lemma header_upper (r : Width.Reading (G.map (bitsAt F)))
    (s : Finset Plane) (hs : s.Nonempty) (A : Type) [Finite A] [Nonempty A]
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, F u (Ice.header k s A) ≤ Flat.width s * log (Nat.card A) + δ := by
  filter_upwards [eventually_map.mp (Width.upper A r s hs hd)] with u h
  rw [bitsAt_live u (Raw.label_ne k _ A),div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne'] at h
  exact h

namespace Local
open Ice
variable (r : Local G Flat.width (trivAV k) F)
include r

lemma restrict {x y : Live k Plane} (h : x.val.Res y.val) :
    ∀ᶠ u in G, F u y ≤ F u x := by
  obtain ⟨X,hx⟩ := Obj.exists_rep x.val
  obtain ⟨Y,hy⟩ := Obj.exists_rep y.val
  have nx := Raw.obj_ne.mp (ne_of_eq_of_ne hx (mem_nonZeroDivisors_iff_ne_zero.mp x.property) :
      X.obj ≠ 0)
  have ny := Raw.obj_ne.mp (ne_of_eq_of_ne hy (mem_nonZeroDivisors_iff_ne_zero.mp y.property) :
      Y.obj ≠ 0)
  have a : Live.of X.lay X.val nx = x := Subtype.ext hx
  have c : Live.of Y.lay Y.val ny = y := Subtype.ext hy
  rw [←hx,←hy,Obj.res_obj] at h
  let := Fintype.ofFinite X.X
  obtain ⟨f,hf,eq⟩ := (Layout.res_iff ..).mp h
  rw [←a,←c]
  exact r.kernel (.intro X.lay Y.lay X.val Y.val nx ny f hf (fun _ => trivAV_le_one _) eq)

lemma nonneg (x : Live k Plane) : ∀ᶠ u in G, 0 ≤ F u x := by
  filter_upwards [r.unit, r.restrict (x := x) (y := 1) (Obj.Res.one
    (mem_nonZeroDivisors_iff_ne_zero.mp x.property))] with u a b
  exact a.symm.le.trans b

lemma prices (rows : Width.Reading (G.map (bitsAt F))) (nn : ∀ s : Finset Plane, s.Nonempty → 0 ≤ Flat.width s) :
    Bounds G Flat.width (trivAV k) F where
  nn := nn
  bounded x := by
    obtain ⟨a,ht,rfl⟩ := Live.exists_raw x
    have : Nonempty a.X := ⟨(Function.ne_iff.mp ht).choose⟩
    let s := insert (0:Plane) a.lay.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have law : (header k s a.X).val.Res (Live.of a.lay a.val ht).val := by
      apply Raw.format _ a
      rw [Subtype.range_val]
      intro x hx
      exact Finset.mem_insert_of_mem ((a.lay.finite_supp.mem_toFinset).mpr hx)
    refine ⟨Flat.width s * log (Nat.card a.X) + 1,?_⟩
    filter_upwards [r.restrict law,header_upper rows s hs a.X one_pos] with z x y
    exact x.trans y
  scalar c hc := by
    have h : (1 : Obj k Plane).Res (PriceDescent.scalar Plane hc).val :=
      Obj.Res.pure one_ne_zero ((Layout.subsingle Plane Unit).pure_const c)
    filter_upwards [r.restrict (x:=1) h,r.nonneg (PriceDescent.scalar Plane hc),
      r.unit] with z a b t
    rw [trivAV_eq_one hc,log_one]
    exact le_antisymm (a.trans_eq t) b
  label s A _ _ hs _ hd := by
    obtain ⟨a⟩ := ‹Nonempty A›
    have ht : shared s A k ≠ 0 :=
      Function.ne_iff.mpr ⟨fun _ => a,by simp [shared]⟩
    filter_upwards [header_upper rows s hs A hd] with u h
    rw [read_of _ ht,WithBot.coe_le_coe]
    exact h

def calibrated (nn : ∀ s : Finset Plane, s.Nonempty → 0 ≤ Flat.width s)
    (wires : Wires G F) : Family G (trivAV k) (id : Plane → Plane) where
  val := F
  exact := r
  bounds := r.prices (read_wires r.mul (fun h => r.restrict h) wires) nn
  channelNear := wires

end Local
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
