module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Family.JFamily
public import RH.Tensor.Cost.Sum
public import RH.Tensor.Cost.Labels
public import RH.Tensor.Layout.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds from a supplied upper estimate on common labels. On the
residue side this estimate is inherited from the same zero-one lift,
before there is a family with a placement inequality. -/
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

def Wires (G : Filter Ω) (F : Ω → Live k Plane → ℝ) : Prop :=
  ∀ (x y : Plane) (A : Type) [Finite A] [Nonempty A] (δ : ℝ), 0 < δ →
    ∀ᶠ u in G, |F u (link k x y A) - dist x y * log (Nat.card A)| ≤ δ

def bitsAt (F : Ω → Live k Plane → ℝ) (u : Ω) (x : Obj k Plane) : ℝ :=
  if h : x = 0 then 0 else F u ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr h⟩ / log 2

def Headers (G : Filter Ω) (F : Ω → Live k Plane → ℝ) : Prop :=
  ∀ (s : Finset Plane), s.Nonempty → ∀ (A : Type) [Finite A] [Nonempty A]
    {δ : ℝ}, 0 < δ → ∀ᶠ u in G, F u (Ice.header k s A) ≤ Flat.width s * log (Nat.card A) + δ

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

lemma prices (caps : Headers G F) (nn : ∀ s : Finset Plane, s.Nonempty → 0 ≤ Flat.width s) :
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
    filter_upwards [r.restrict law,caps s hs a.X one_pos] with z x y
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
    filter_upwards [caps s hs A hd] with u h
    rw [read_of _ ht,WithBot.coe_le_coe]
    exact h

def calibrated (nn : ∀ s : Finset Plane, s.Nonempty → 0 ≤ Flat.width s)
    (caps : Headers G F) (wires : Wires G F) : Family G (trivAV k) (id : Plane → Plane) where
  val := F
  width := Flat.width
  length := fun _ => dist
  geometry := .inl rfl
  exact := r
  bounds := r.prices caps nn
  channelNear := wires

end Local
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
