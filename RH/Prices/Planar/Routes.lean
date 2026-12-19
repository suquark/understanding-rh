module
public import RH.Prices.Planar.TwoRoutes
public import RH.Prices.Interpolate.ExactLift

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter ShortFit Unfixed
open scoped Classical
noncomputable section
namespace FiniteRoutes
variable {K S : Type} [Field K] {F : Filter (Row K S)}

structure Routes (d : Distance S) (ε : ℝ) : Prop extends IsPseudo d where
  two_routes : ∀ {t u : ℝ}, 0 ≤ t → 0 ≤ u → ∀ x y z w p q m n : S,
    2*(t*d x y + u*d z w) ≤
      t*(d x p+d y q)+u*(d z p+d w q)+
      (t*(d x m+d y n)+u*(d w m+d z n)) + d p q^2 + d m n^2 + (t^2+u^2)/2 + ε

/-- All weights and all positions use the same row. -/
theorem with_bounds [Fintype S] (law : Sheet F id) {H C N ε : ℝ} (he : 0 ≤ ε) (hn : 0 ≤ H)
    (cap : ∀ᶠ s in F, ∀ i j, distTable s i j ≤ H)
    (price : ∀ᶠ s in F, sumCost K S s ≤ C)
    (hp : 0 < N) (precision : 19*H+C ≤ N*(ε/2)) :
    ∀ᶠ s in F, Routes (distTable s) ε := by
  have joint : ∀ᶠ s in F, ∀ x y z w p q m n : S, Cross (distTable s) H (ε/2) x y z w p q m n := by
    simp only [eventually_all]
    exact finite_cross law hn cap price hp precision
  filter_upwards [pseudo law,cap,joint] with s metric bound comp
  exact ⟨metric,fun {_ _} ht hu x y z w p q m n =>
    unbounded metric hn he bound ht hu (comp x y z w p q m n)⟩

theorem edge_cap [Fintype S] (b : InsertRows.Bounded F) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ s in F, ∀ i j, distTable s i j ≤ H := by
  choose a top using fun i j : S => b (Raw.edge K i j (Fin 2)).obj
  refine ⟨∑ i, ∑ j, |a i j|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg
    fun _ _ => abs_nonneg _,?_⟩
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [top i j] with s h
  have l := Finset.single_le_sum (f:=fun j => |a i j|) (s:=Finset.univ)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have u := Finset.single_le_sum (f:=fun i => ∑ j, |a i j|) (s:=Finset.univ)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact h.trans ((le_abs_self _).trans (l.trans u))

/-- No limit of any price is taken. The sets on which these inequalities
hold can depend on the requested error. -/
theorem routes [Fintype S] (law : Sheet F id) (b : InsertRows.Bounded F)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ s in F, Routes (distTable s) ε := by
  obtain ⟨H,hn,cap⟩ := edge_cap b
  obtain ⟨C,price⟩ := b (Raw.label K (id : S → S) Bool).obj
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 ((19*H+C)/(ε/2)))
  obtain ⟨np,pre⟩ := max_lt_iff.mp hN
  exact with_bounds law he.le hn cap price np ((div_lt_iff₀ (half_pos he)).mp pre).le

end FiniteRoutes
