-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.FiniteCuts.Splitting.Variables

/-! Successive independent cuts of labels, one per requested pair. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Tables
open MvPolynomial Scene

variable {R L M Y : Type} [CommRing R]

structure Ready (U : Bose R M Y) (c : M → L) (p : ℕ) (d : ℕ → Line)
    {t : ℝ} (h : 0 < t) (z : Key R L → Signal R M Y) (S : Finset (Key R L)) : Prop where
  centered : ∀ k, U.Taps (z k) 0
  query : ∀ k ∈ S, Halves U p (7*t/8) (line h (d k.1))
    (Signal.C (k.2 ∘ c)) (Signal.C (k.2 ∘ c) - z k) (z k)

theorem Ready.previous {U : Bose R M Y} {c : M → L} {p : ℕ} {d : ℕ → Line}
    {t : ℝ} {h : 0 < t} {z : Key R L → Signal R M Y} {S W : Finset (Key R L)}
    (r : Ready U c p d h z S) (hw : W ⊆ S) : Ready U c p d h z W :=
  ⟨r.centered,fun k hk => r.query k (hw hk)⟩

theorem supply (U : Bose R M Y) (c : M → L) (p : ℕ) (d : ℕ → Line)
    {t : ℝ} (h : 0 < t) (S : Finset (Key R L)) {ε : ℝ} (he : 0 < ε) :
    ∃ (Z : Type) (V : Bose R M Z) (i : Y → Z) (z : Key R L → Signal R M Z),
      U.Path V i ε ∧ Ready V c p d h z S := by
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    exact ⟨_,U,id,fun _ => Signal.C 0,.refl U he.le,fun _ => Taps.center _,
      fun k hk => (Finset.notMem_empty k hk).elim⟩
  | @insert k S hk ih =>
    obtain ⟨Z,V,j,z,path,r⟩ := ih (half_pos he)
    obtain ⟨W,B,i,u,v,path',_,hv,q⟩ := bisect (T:=V) (Taps.center (k.2 ∘ c))
      p (line h (d k.1)) (show 0 < 7*t/8 by positivity) (half_pos he)
    rw [Signal.rename_C] at q
    refine ⟨_,B,_,Function.update (fun l => Signal.rename i (z l)) k v,
      (path.trans path').mono (add_halves _).le,?_,?_⟩
    · intro l
      by_cases hl : l = k
      · rw [hl,Function.update_self]; exact hv
      · rw [Function.update_of_ne hl]; exact path'.embeds.taps (r.centered l)
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl|ha
    · rw [Function.update_self,← q.sum,add_sub_cancel_right]
      rw [q.sum]
      exact q
    · rw [Function.update_of_ne (show l ≠ k from fun e => hk (e ▸ ha))]
      simpa only [map_sub, Signal.rename_C] using (r.query l ha).rename path'.embeds
end Tables
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
