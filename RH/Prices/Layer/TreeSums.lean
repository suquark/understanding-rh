module
public import RH.Prices.Layer.TreeTile

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

variable {X : Type} {R : Rows K X} {p : Price K X} {c : Trial K ι} {A : ℝ}

lemma Plan.floor (ok : Plan c A r) :
    c.γ - 5/8 ≤ (1-r.h)^Fintype.card ι * (c.γ - 3/8) := by
  have hu := pow_le_one₀ (sub_nonneg.mpr r.h_le) (by linarith [r.hpos] : 1-r.h ≤ 1)
    (n := Fintype.card ι)
  have hl := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (show -2 ≤ -r.h by linarith [r.h_le]) (Fintype.card ι))
    (c.nn)
  rw [← sub_eq_add_neg] at hl
  linarith only [hl,hu,ok.strip]

lemma sum_line (s : Finset J) (v : J → Obj K I) :
    ∃ l : Line (Obj K I), ∀ p, l.val p = ∑ j ∈ s, p (v j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.fixed 0,by simp⟩
  | insert j s hj ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨plus (.var (v j)) l,fun p => by simp [sum_insert hj,plus,hl]⟩

lemma tile_fill [Nonempty ι] (p : Price K X) (a : Boundary ι r → X)
    (g : Mesh ι X) (x : Tile ι r b) (T) :
    p (Obj.map (fill b a g) ((device K ι r b).place x T)) =
      p (Obj.map (stencil g x.val) T) := by
  rw [Device.place,Obj.map_map]
  rfl

theorem smooth_sum [Fintype X] (R : Rows K X) (e : I → X)
    {l n : ℕ} (f : Mesh ι X) (V : Obj K ι) :
    ∀ᶠ p in R.rows, ∀ h : IsPseudo (distTable p), letI := h.space
      ∀ g : Mesh ι X, Averaged (MidCost p e V) l f g → ∀ m : ℕ, m+l ≤ n →
        ∑ x ∈ grid ι m, p (Obj.map (stencil g x) V) ≤
          ∑ x ∈ grid ι n, p (Obj.map (stencil f x) V) := by
  have nn := eventually_all.mpr fun j => R.laws.nonneg (Obj.map j V)
  filter_upwards [nn] with p pos h
  let := h.space
  intro g hg m hm
  refine hg (fun g => (∑ x ∈ grid ι m, p (Obj.map (stencil g x) V)) ≤
      ∑ x ∈ grid ι n, p (Obj.map (stencil f x) V)) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y), p (Obj.map (stencil f z) V) := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t + y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pos _)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v w hu hv _ cv
    have h (x : ι → ℕ) :
        p (Obj.map (stencil w x) V) ≤ (1-1/2)*p (Obj.map (stencil u x) V)
          + 1/2*p (Obj.map (stencil v x) V) :=
      cv (fun i => .inr (x+step i 1))
    refine (sum_le_sum (fun x _ => h x)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith only [hu,hv]
end FiniteStock
