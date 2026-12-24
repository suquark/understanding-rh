-- Modified for the binary proof. See NOTICE.
module
public import RH.Coefficients.FiniteCuts.Splitting.Simultaneous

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
    (K : Set ℝ) (J : Finset ι) : Goal R r.M r.vars where
  holds V _ := ∀ i ∈ J, ∃ g, V.Tag p a (Signal.C (f i ∘ r.c)) g ∧
    ∀ z : Plane, s z ∈ K → 13*s z/16 ≤ g z
  keep h e i hi := by
    obtain ⟨g,t,c⟩ := h i hi
    exact ⟨g,by simpa only [Signal.rename_C] using e.tag t,c⟩

theorem Secured.finite {f : ι → L → R} (h : ∀ i, Secured T p a (f i) s K)
    (J : Finset ι) (r : Receiver T) : Can r.U (packet r p a f s K J) := by
  induction J using Finset.induction_on with
  | empty => exact Can.base (fun _ hi => (Finset.notMem_empty _ hi).elim)
  | @insert i J _ ih =>
    apply (ih.both (h i r)).map
    rintro Y U j ⟨ho,⟨g,t,q⟩⟩ l hl
    rcases Finset.mem_insert.mp hl with rfl|hh
    · rw [Signal.rename_C] at t
      exact ⟨_,t,q⟩
    exact ho l hh

theorem Secured.joint [Fintype ι] {f : ι → L → R} (h : ∀ i, Secured T p a (f i) s K)
    (r : Receiver T) (ε : ℝ) (he : 0 < ε) :
    ∃ (Y : Type) (V : Bose R r.M Y) (j : r.vars → Y),
      r.U.Path V j ε ∧ ∀ i, ∃ g, V.Tag p a (Signal.C (f i ∘ r.c)) g ∧
      ∀ z : Plane, s z ∈ K → 13*s z/16 ≤ g z := by
  obtain ⟨Y,V,j,path,q⟩ := (Secured.finite h Finset.univ r).run he
  exact ⟨_,_,_,path,fun i => q i (Finset.mem_univ _)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
