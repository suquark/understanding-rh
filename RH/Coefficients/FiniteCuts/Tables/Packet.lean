module
public import RH.Coefficients.FiniteCuts.Tables.Wedge

/-! Commit to a common margin before any receivers. Build a single
path for all the outputs. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

variable {R L X ι : Type} [CommRing R] {T : Catalogue R L X}
    {p a : ℕ} {s : Plane → ℝ} {K : Set ℝ}

def packet (r : Receiver T) (p a : ℕ) (f : ι → L → R) (s : Plane → ℝ)
    (K : Set ℝ) (η : ℝ) (J : Finset ι) : Goal R r.M r.vars where
  holds V _ := ∀ i ∈ J, ∃ g, V.Tag p a (Signal.C (f i ∘ r.c)) g ∧
    ∀ z : Plane, s z ∈ K → 3*s z/4 + η ≤ g z
  keep h e i hi := by
    obtain ⟨g,t,c⟩ := h i hi
    exact ⟨g,by simpa only [Signal.rename_C] using e.tag t,c⟩

theorem Secured.finite {f : ι → L → R} (h : ∀ i, Secured T p a (f i) s K)
    (J : Finset ι) : ∃ η : ℝ, 0 < η ∧ ∀ r : Receiver T, Can r.U (packet r p a f s K η J) := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨1,one_pos,fun _ => Can.base (fun _ hi => (Finset.notMem_empty _ hi).elim)⟩
  | @insert i J _ ih =>
    obtain ⟨η,hη,old⟩ := ih
    obtain ⟨b,hb,new⟩ := h i
    refine ⟨min η b,lt_min hη hb,fun r => ?_⟩
    apply ((old r).both (new r)).map
    rintro Y U j ⟨ho,⟨g,t,q⟩⟩ l hl
    rcases Finset.mem_insert.mp hl with rfl|hh
    · rw [Signal.rename_C] at t
      exact ⟨_,t,fun z hz => (add_le_add le_rfl (min_le_right _ _)).trans (q z hz)⟩
    obtain ⟨v,d,w⟩ := ho l hh
    exact ⟨_,d,fun z hz => (add_le_add le_rfl (min_le_left _ _)).trans (w z hz)⟩

theorem Secured.joint [Fintype ι] {f : ι → L → R} (h : ∀ i, Secured T p a (f i) s K) :
    ∃ d : ℕ, ∀ (r : Receiver T) (ε : ℝ), 0 < ε →
    ∃ (Y : Type) (V : Bose R r.M Y) (j : r.vars → Y),
      r.U.Path V j ε ∧ ∀ i, ∃ g, V.Tag p a (Signal.C (f i ∘ r.c)) g ∧
      ∀ z : Plane, s z ∈ K → 3*s z/4 + 1/((d:ℝ)+1) < g z := by
  obtain ⟨η,hη,mk⟩ := Secured.finite h Finset.univ
  obtain ⟨d,hd⟩ := exists_nat_gt (1/η)
  have lt : 1/((d:ℝ)+1) < η := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hη,(div_lt_iff₀ hη).mp hd]
  refine ⟨d,fun r _ he => ?_⟩
  obtain ⟨Y,V,j,path,q⟩ := (mk r).run he
  refine ⟨_,_,_,path,fun i => ?_⟩
  obtain ⟨v,t,c⟩ := q i (Finset.mem_univ _)
  exact ⟨_,t,fun z hz => lt_of_lt_of_le (add_lt_add_right lt _) (c z hz)⟩


end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
