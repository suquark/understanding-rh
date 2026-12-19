module
public import RH.Prices.Program.H17Prices

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]

open TensorHeight.Panel TensorHeight.Checked OneTarget
namespace Plan
variable {n : ℕ} [Nonempty (Fin n)] {S X : Type} [Finite S] [Fintype X]
variable [NumberField K] [TensorHeight.Rows K]
variable (a : Query K (Fin n) S X)
  (old : a.m.Allows ((ShortFit.allowedKit K).rules (Fin n)).use)

include old in
lemma one_rule :
    let b := nextBatch a.stage
    let h := TensorHeight.Checked.sheet (a.shape.outline b) a.j
    ∀ g : (a.shape.outline b).B → Plane, issued (Menu.map g h.1,Menu.map g h.2) := by
  intro b h g
  have same : a.panel = h := a.panel_eq
  rw [← same]
  exact (Derives.grid a (fun z hz => (old z hz).choose)
    (fun z hz => (old z hz).choose_spec.tree)).relabel g

def stop (old : a.m.Allows ((ShortFit.allowedKit K).rules (Fin n)).use) :
    Plan fun p => (∀ u ∈ a.shape.tests, p (Obj.map a.v u.1) ≤ u.2) → False := by
  let f := nextBatch a.stage
  let g := Certified.sites a.shape f
  have metric (i j) : dist (g i) (g j) = f.h * dist (refPos f a.shape.v i)
      (refPos f a.shape.v j) := by
    unfold g Certified.sites
    rw [dist_smul₀,Real.norm_of_nonneg f.hpos.le]
  have eq : g ∘ far f = a.v := by
    funext i
    change f.h • (f.n:ℝ) • a.v i = _
    rw [smul_smul,mul_comm,f.n_mul_h,one_smul]
  let cut := window (a.shape.outline f) g a.j (one_rule a old g) f.hpos metric
  refine (cut.both (edges (Finset.univ.image g))).thenDo fun p h paid => ?_
  obtain ⟨no,ed⟩ := h
  have wire (i j) : p (Raw.edge K (g i) (g j) (Fin 2)).obj = dist (g i) (g j) :=
    ed _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  apply no wire
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    change p (Obj.map g (Raw.edge K _ _ (Fin 2)).obj) ≤ _
    rw [←Raw.map_obj,Raw.map_edge,wire,metric]
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  change p (Obj.map g (Obj.map (far f) u.1)) ≤ f.h * (f.n * u.2)
  rw [←mul_assoc,mul_comm f.h,f.n_mul_h,one_mul,Obj.map_map,eq]
  exact paid _ (a.shape.mem_columns.mp hu)
end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter HeightCount GridApprox Book Schedule Tensor.Tropical.Units
open Certified Certified.Kit Certified.Kit.LocalSheet Certified.Watch Certified.FiniteInput
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows

variable {K : Type} [Field K]

open OneTarget
namespace Plan
variable {T : Obj K Plane} {S X : Type} [Finite S] [Fintype X]
  [NumberField K] [TensorHeight.Rows K]

def moved (t : Card (ShortFit.allowedKit K) T) (s : S → Plane)
    (L : Layout S X) (z : X → K) (e : LocalIndex K → X → K)
    (nz : T ≠ 0) (part : Obj.map s (Raw.of L z).obj ∣ T) :
    Plan fun p => ∀ v ∈ insert z (Finset.univ.image (fun w => z - e w)),
      p (Obj.map t.substitute (Obj.map s (Raw.of L v).obj)) ≤ p (Obj.map s (Raw.of L v).obj) + 1/64 := by
  let first := replacement t s L z z nz part
  let rest := all fun w => replacement t s L z (z - e w) nz part
  refine (first.both rest).thenDo fun p h x hx => ?_
  rcases Finset.mem_insert.mp hx with rfl|m
  · exact h.1
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact h.2 i

omit [NumberField K] [TensorHeight.Rows K] in
/-- Rounding up the distances to the occupied slots costs less than one
quarter in total, including the error of the rational placement. -/
lemma radial_le (t : Card (ShortFit.allowedKit K) T) (s : S → Plane) [Fintype S]
    (Y : Raw K Plane) (part : Y.obj ∣ T) (D : ℕ)
    (budget : (∑ i, dist (s i) 0) ≤ D) :
    (IntPanel.radial t.a.u (Set.finite_range (t.d.index ∘ s)).toFinset:ℝ) ≤ (D:ℝ)+1/4 := by
  let k := t.d.index ∘ s
  let I := (Set.finite_range k).toFinset
  let f := position ∘ t.a.u
  have img : I = Finset.univ.image k := by ext; simp [I]
  have small : (∑ i ∈ I, dist (t.d.X i) 0) ≤ D := by
    rw [img]
    refine (Finset.sum_image_le_of_nonneg (f:=fun i => dist (t.d.X i) 0)
      (g:=k) (fun _ _ => dist_nonneg)).trans ((Finset.sum_le_sum ?_).trans budget)
    intro i _
    by_cases h : s i ∈ t.d.P
    · change dist (t.d.X (t.d.index (s i))) 0 ≤ _
      rw [t.d.site h]
    · simp [k,Sites.X,Sites.index,seat,lookupAt,OneTarget.onto,h]
  have low : (Y.map t.d.index).obj ∣ t.a.T := by
    rw [t.ok.1,Raw.map_obj]
    exact map_dvd (Obj.map t.d.index) part
  have close : (∑ i ∈ I, dist (f i) (t.d.X i)) ≤ 1/64 := by
    refine (Finset.sum_le_univ_sum_of_nonneg (s:=I)
      (f:=fun i => dist (f i) (t.d.X i)) (fun _ => dist_nonneg)).trans ?_
    have u := (travel_budget t _ low).2
    exact (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => dist_nonneg)
      (le_max_left ..)).trans u
  have route : (∑ i ∈ I, dist (f i) 0) ≤ (D:ℝ)+1/64 := by
    refine (Finset.sum_le_sum (fun i _ => dist_triangle (f i) (t.d.X i) 0)).trans ?_
    rw [Finset.sum_add_distrib]
    linarith only [small,close]
  have up : (IntPanel.radial t.a.u I:ℝ) ≤ (∑ i ∈ I, dist (f i) 0) + 3/16 :=
    (IntPanel.radial_bounds t.a.u I).2
  exact up.trans (by linarith only [route])

/-- Prepare a comparison for each integer charge below the threshold
plus the stated margin. The later readings choose which comparison applies. -/
def exclude (t : Card (ShortFit.allowedKit K) T) (nz : T ≠ 0) (Y : Raw K Plane)
    (s : S → Plane) [Fintype S] (L : Layout S X) (z : X → K)
    (out : T = Obj.map s (Raw.of L z).obj * Y.obj)
    (hn : (Raw.of L z).obj ≠ 0) (hz : IntegralEntries z)
    (u : Places K → ℤ) (hu : ledger u ≤ 0)
    (c : ℚ) (hc : 0 ≤ (c:ℝ)) (D M N : ℕ) (hm : 22+(D:ℝ) ≤ (M:ℝ)*c)
    (e : TensorHeight.Row K → X → K) (checked : Clears u M N z e)
    (size : (∑ i, dist (s i) 0) ≤ D) :
    Plan fun p => p T ≤ t.value + 1/64 →
      (∀ w, let v := (Raw.of L (z - errors z e w)).obj;
        v ≠ 0 → p (Obj.map s v) + 22 + (c:ℝ)*N + D ≤ p (Obj.map s (Raw.of L z).obj)) →
      False := by
  let Z := (Raw.of L z).obj
  have split : T = Obj.map s Z * Y.obj := out
  let k := t.d.index ∘ s
  have eq : t.a.T = Obj.map k Z * Obj.map t.d.index Y.obj := by
    rw [t.ok.1]
    change Obj.map t.d.index T = _
    refine (congrArg (Obj.map t.d.index) split).trans ?_
    rw [map_mul,Obj.map_map]
  have live : Obj.map s Z * Y.obj ≠ 0 := split ▸ nz
  have dvd : Y.obj ∣ T := ⟨Obj.map s Z,split.trans (mul_comm _ _)⟩
  let H := IntPanel.radial t.a.u (Set.finite_range k).toFinset
  have d : (H:ℝ) ≤ D+1/4 := radial_le t s Y dvd D size
  let query (j : Fin t.a.count) : Query K t.d.SlotOf S X :=
    ⟨t.a,k,L,z,hn,hz,Obj.map t.d.index Y.obj,eq,j.val,u,hu,c,
     by exact_mod_cast hc,M,N,e,checked⟩
  let windows := all fun j => stop (query j) t.ok.2.1
  let mult := mul (Obj.map s Z) Y.obj
  let base := shift t Y Y nz dvd rfl Set.Subset.rfl
  let moves := moved t s L z (errors z e) nz ⟨Y.obj,out⟩
  refine (windows.both (mult.both (base.both moves))).thenDo fun p laws bound paid => ?_
  have price : p T = p (Obj.map s Z) + p Y.obj := (congrArg p split).trans
    (laws.2.1 (left_ne_zero_of_mul live) (right_ne_zero_of_mul live))
  -- All tests have already been scheduled. Only their verification uses this floor.
  let j := ⌊p (Obj.map s Z)⌋₊
  have lower : (j:ℝ) ≤ p (Obj.map s Z) := Nat.floor_le (p.nn _)
  have upper : p (Obj.map s Z) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have last := (Rat.cast_le (K:=ℝ)).mpr
    (show t.a.value + 1/32 ≤ (t.a.count:ℚ) from Nat.le_ceil _)
  push_cast at last
  change p T ≤ (t.a.value:ℝ) + 1/64 at bound
  have inside : j < t.a.count := by
    exact_mod_cast (show (j:ℝ) < t.a.count by
      linarith only [lower,last,bound,price,p.nn Y.obj])
  let i : Fin t.a.count := ⟨j,inside⟩
  apply laws.1 i
  intro v hv
  change v ∈ insert ((query i).Y,((query i).y:ℝ)) (query i).shape.Q at hv
  rw [(query i).real_fees] at hv
  rcases Finset.mem_insert.mp hv with rfl|mem
  · change p (Obj.map (position ∘ t.a.u) (Obj.map t.d.index Y.obj)) ≤
      ((t.a.value + 3/64 - (j:ℚ) : ℚ) : ℝ)
    rw [Obj.map_map]
    push_cast
    have low : p (Obj.map t.substitute Y.obj) ≤ p Y.obj + 1/64 := laws.2.2.1
    linarith only [bound,price,lower,low]
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp mem
  have atx : Obj.map (query i).v (Obj.map k x.1) =
      Obj.map t.substitute (Obj.map s x.1) := by rw [Obj.map_map,Obj.map_map]; rfl
  change p (Obj.map (query i).v (Obj.map k x.1)) ≤ x.2-(H:ℝ)
  rw [atx]
  rcases Finset.mem_insert.mp hx with rfl | v
  · refine (laws.2.2.2 z (Finset.mem_insert_self ..)).trans ?_
    change p (Obj.map s Z) + 1/64 ≤ (j:ℝ)-20+(c:ℝ)*M-(H:ℝ)
    linarith only [hm,d,upper]
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp v
  refine (laws.2.2.2 _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ w)))).trans ?_
  have gap := paid w (Finset.mem_filter.mp hw).2
  change _ ≤ ((j:ℝ)-20-(c:ℝ)*N-(H:ℝ))
  unfold Z at upper
  linarith only [gap,d,upper]

end Plan
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Ledger.Docket.HeightRows
end
