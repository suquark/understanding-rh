module
public import RH.Prices.Layer.TreeSamples
public import RH.Prices.Transit.BoardRows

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

lemma pass_map {w : Cube.Checked.Outline K} {f : w.B → I} {k : I → J}
    (old : Preserves A.rows k B.rows)
    (ok : ∀ᶠ p in A.rows, Pass w (p ∘ Obj.map f)) :
    ∀ᶠ p in B.rows, Pass w (p ∘ Obj.map (k ∘ f)) := by
  have eq (V : Obj K w.B) (y : ℝ) (h : ∀ᶠ p in A.rows, p (Obj.map f V) ≤ y) :
      ∀ᶠ p in B.rows, p (Obj.map (k ∘ f) V) ≤ y := by
    simpa [Obj.map_map] using old.le (.var (Obj.map f V)) (.fixed y) h
  have hi (V : Obj K w.B) (y : ℝ) (h : ∀ᶠ p in A.rows, y ≤ p (Obj.map f V)) :
      ∀ᶠ p in B.rows, y ≤ p (Obj.map (k ∘ f) V) := by
    simpa [Obj.map_map] using old.le (.fixed y) (.var (Obj.map f V)) h
  have pairs : ∀ᶠ p in B.rows, ∀ ij ∈ w.window.pairs,
      |distTable (p ∘ Obj.map (k ∘ f)) ij.1 ij.2 - dist (w.b ij.1) (w.b ij.2)| ≤ w.window.tol := by
    simp only [←List.mem_toFinset]
    refine (eventually_all_finset _).mpr ?_
    intro ij hm
    let V := (Raw.edge K ij.1 ij.2 (Fin 2)).obj
    let z := dist (w.b ij.1) (w.b ij.2)
    have bounds : ∀ᶠ p in A.rows, |p (Obj.map f V)-z| ≤ w.window.tol :=
      ok.mono fun _ u => u.1 _ (List.mem_toFinset.mp hm)
    have l := hi V (z-w.window.tol) (bounds.mono fun _ m => by linarith only [(abs_le.mp m).1])
    have u := eq V (z+w.window.tol) (bounds.mono fun _ m => by linarith only [(abs_le.mp m).2])
    filter_upwards [l,u] with p a b
    change |p (Obj.map (k ∘ f) V)-z| ≤ w.window.tol
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine pairs.and ?_
  simp only [←List.mem_toFinset]
  refine (eventually_all_finset _).mpr fun W hw =>
    eq W.1 _ (ok.mono fun p m => m.2 _ (List.mem_toFinset.mp hw))

lemma read_map (p : Price K J) (f : I → J) :
    distTable (p ∘ Obj.map f) = fun a b => distTable p (f a) (f b) :=
  funext fun a => funext fun b => mapped p a b

lemma in_net {c : Trial K ι} {p : Price K J} {f : Boundary ι r → J} [PseudoMetricSpace J]
    (h : Pass (c.outline r) (p ∘ Obj.map f)) (ed : distTable p = dist) : Net c.v f := by
  have u := (accept_near h).1
  rw [read_map,ed] at u
  exact u

lemma pull_settled (cl : Settled B.rows id) (f : I → J) :
    Settled (cutRows B f).rows id := by
  intro r v
  have h := cl.linear (fun y => Line.var (Obj.map f y))
  exact eventually_map.mpr (h _ fun δ hd => eventually_map.mp (v δ hd))

lemma pull_kept {f : I → J} {u : T → J} {e : I → T}
    (h : Preserves A.rows f B.rows) (eq : u ∘ e = f) :
    Preserves A.rows e (cutRows B u).rows := by
  intro r v
  apply eventually_map.mpr
  filter_upwards [h r v] with p l
  simpa only [Function.comp_apply,Obj.map_map,eq] using l
end FiniteStock
