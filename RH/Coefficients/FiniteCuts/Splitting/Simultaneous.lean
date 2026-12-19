module
public import RH.Coefficients.FiniteCuts.Splitting.Scene

/-! One positive margin, chosen before all receiving systems. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a : ℕ} {A : LimitSet} {f : L → R} {s : Plane →ₗ[ℝ] ℝ}

def Secured (T : Catalogue R L X) (p a : ℕ) (f : L → R)
    (s : Plane → ℝ) (K : Set ℝ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ r : Receiver T, Can r.U (above (Signal.C (f ∘ r.c)) p a s K η)

theorem Stable.band (h : Stable T p a f A) {l r : ℝ} (hl : 0 < l) (hr : l ≤ r)
    (ok : clearOf A (Icc l r) s) : Secured T p a f s (Icc l r) := by
  obtain ⟨m,c⟩ := h
  obtain ⟨d,hd,u⟩ := uniform m (intervals l r) ok
  have he := half_pos hd
  refine ⟨d/2/4,by linarith,fun v => Can.grid hr he ?_⟩
  intro t ht
  apply (c v (d/2,t) he (hl.trans_le ht.1)).map
  intro Y U i hc
  exact On.mono hc (fun z hz => u _ he.le (half_lt_self hd) t ht z hz)

variable {K H : Set ℝ} {s : Plane → ℝ}

theorem Secured.merge (h : Secured T p a f s K) (k : Secured T p a f s H) :
    Secured T p a f s (K ∪ H) := by
  obtain ⟨b,hb,u⟩ := h
  obtain ⟨d,hd,v⟩ := k
  exact ⟨min b d,lt_min hb hd,fun r =>
    ((u r).less (min_le_left b d)).merge ((v r).less (min_le_right b d))⟩

theorem Secured.restrict (h : Secured T p a f s K) (sub : H ⊆ K) :
    Secured T p a f s H := by
  obtain ⟨b,hb,u⟩ := h
  exact ⟨b,hb,fun r => (u r).restrict sub⟩

theorem Secured.one (h : Secured T p a f s K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (r : Receiver T) (ε : ℝ), 0 < ε →
    ∃ (Y : Type) (V : Bose R r.M Y) (j : r.vars → Y) (g : PL),
      r.U.Path V j ε ∧ V.Tag p a (Signal.C (f ∘ r.c)) g ∧
      ∀ z : Plane, s z ∈ K → 3*s z/4 + η ≤ g z := by
  obtain ⟨η,hη,mk⟩ := h
  refine ⟨η,hη,fun r _ he => ?_⟩
  obtain ⟨Y,V,j,path,g,c,q⟩ := (mk r).run he
  rw [Signal.rename_C] at c
  exact ⟨_,_,_,_,path,c,q⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
