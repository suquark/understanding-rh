module
public import RH.Prices.Derivation.Control

/-! A numbered trial can be evaluated in any family of finite tables.
Pulling a table back along a map of sites preserves its tested comparisons.
Several alternatives can acquire the same image. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit.Local
open Numeric
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] {B : Kit K}
  {Ω : Type*} {F : Filter Ω} {v : Ω → Obj K I → ℝ} (r : Local B F v)

omit [Fintype I] in
private lemma single_eq {x y : Obj K I} {hx : x ≠ 0} {hy : y ≠ 0}
    (e : Menu.single x hx = Menu.single y hy) : x = y :=
  (Menu.mem_single hy).mp (e ▸ (show x ∈ Menu.single x hx from rfl))

include r

lemma pull (f : J → I) : Local B F (fun w i => v w (Obj.map f i)) where
  zero := by simpa only [map_zero] using r.zero
  pos _ := r.pos _
  mul hx hy := by
    simp only [map_mul]
    exact r.mul (by simpa using hx) (by simpa using hy)
  trade hx t ht h := by
    have valid (j) (hj : j ∈ t.image (Menu.map f)) : Menu.Atom j := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨_,_,rfl⟩ := ht i hi
      rw [Menu.map_single]
      exact Menu.atom _
    have use := B.maps f h
    rw [Menu.map_single] at use
    filter_upwards [r.trade _ _ valid use] with w a
    obtain ⟨_,hj₀,_,hy₀,e⟩ := a
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hj₀
    obtain ⟨y,hy,rfl⟩ := Menu.mem_map.mp hy₀
    exact ⟨j,hj,y,hy,e⟩

/-- All tests in one trial hold on the same row. Only the edge errors
remain to be checked, and we may rescale every reading by the same factor. -/
lemma read {m : ℕ} {t : Trial I m} {x : Fin m → Menu K I} (p : Represents B t x)
    {c : ℝ} (hc : 0 ≤ c) (u : I → Site) (δ : ℚ) :
    ∃ (y : Fin m → Obj K I) (ny : ∀ i, y i ≠ 0), (∀ i, x i = Menu.single (y i) (ny i)) ∧
    ∀ᶠ w in F, (∀ i j, |c*v w (Raw.edge K i j (Fin 2)).obj -
      dist (position (u i)) (position (u j))| ≤ (δ:ℝ)) →
      t.close u δ (fun i => c*v w (y i)) := by
  choose y ny eq using p.atom
  refine ⟨y,ny,eq,?_⟩
  have nn : ∀ᶠ w in F, ∀ i, 0 ≤ v w (y i) := eventually_all.mpr fun _ => r.pos _
  have prod (q) (h : q ∈ t.products) :
      ∀ᶠ w in F, v w (y q.2.2) = v w (y q.1) + v w (y q.2.1) := by
    have e := p.products q h
    rw [eq,eq,eq,← Menu.single_mul] at e
    rw [single_eq e]
    exact r.mul (ny _) (ny _)
  have test (q) (h : q ∈ t.tests) : ∀ᶠ w in F, ∃ j ∈ q.2, v w (y q.1) ≤ v w (y j) := by
    have atoms (i) (hi : i ∈ q.2.image x) : Menu.Atom i := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact p.atom j
    have use := p.rules q h
    rw [eq] at use
    filter_upwards [r.trade (ny _) _ atoms use] with w a
    obtain ⟨i,hi,z,hz,e⟩ := a
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    rw [eq,Menu.mem_single] at hz
    exact ⟨j,hj,hz ▸ e⟩
  filter_upwards [nn,(eventually_all_finite t.products.finite_toSet).mpr prod,
    (eventually_all_finite t.tests.finite_toSet).mpr test] with w n a b
  intro fit
  refine ⟨fun i => mul_nonneg hc (n i),?_,?_,?_⟩
  · intro q h
    dsimp only
    rw [a q h,mul_add]
  · intro q h
    obtain ⟨j,hj,z⟩ := b _ h
    exact ⟨j,hj,mul_le_mul_of_nonneg_left z hc⟩
  · intro i j
    have e := p.edges i j
    rw [eq,edgeQuery] at e
    dsimp only
    rw [single_eq e]
    exact fit i j

lemma lower (a : LowerTest K I) (ok : a.Allows (B.rules I).use) {c : ℝ} (pos : 0 ≤ c) :
    ∀ᶠ w in F, a.accepts (fun i j => c*v w (Raw.edge K i j (Fin 2)).obj) →
      (a.value:ℝ) ≤ c*v w a.T := by
  have rep : Represents B a.trial a.item :=
    ⟨a.atoms,a.edges,a.products,fun p hp =>
      ok _ (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩)⟩
  obtain ⟨_,_,eq,read⟩ := r.read rep pos a.u a.δ
  filter_upwards [read] with w good
  intro fit
  have l := a.trial.lower _ _ a.pos a.result (good fit)
  have e := a.target
  rw [eq] at e
  rwa [single_eq e] at l

end Certified.Kit.Local
end
