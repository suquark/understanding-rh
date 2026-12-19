module
public import RH.Digits.Corrections.Evaluate.ClockCodes

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic.Angles
open Fan Geometry ExactSites
variable {p : Params} {c : Frame p} {a : Angles} (h : Exact a c)

noncomputable def sheet (h : Exact a c) := c.gridOf (location h)

theorem cut_ok (i : Fin (4000*p.k+1)) :
    (a.cut p.q p.k i.val:ℝ) = (sheet h).fan.cut i := by
  change _ = located c (a.indices p.q p.k).1 (a.indices p.q p.k).2 i.val
  dsimp only [cut,located]
  cases edge (a.indices p.q p.k).1 (a.indices p.q p.k).2 i.val
  · change ((first p.q + i.val * step p.q p.k:ℚ):ℝ) = mesh p i.val
    rw [Rat.cast_add,Rat.cast_mul,first_ok,step_ok,Rat.cast_natCast]; rfl
  · exact opening_ok h
  · exact closing_ok h

theorem dirs_ok : (a.dirs p.q p.k).Describes (sheet h).fan := by
  refine ⟨nrm_ok h,fun i => ?_⟩
  change point (![1,0] - a.cut p.q p.k i.val • a.nrm) = _
  rw [point_sub,point_smul,nrm_ok h,axis_ok,cut_ok h]
  rfl

theorem time_ok : (fun i => (tick p.q p.k i:ℝ)) = (sheet h).time := by
  funext i
  cases i with
  | back | low => exact first_ok p
  | mid i =>
    dsimp only [tick]
    rw [Rat.cast_add,Rat.cast_mul,first_ok,step_ok,Rat.cast_natCast]; rfl
  | high =>
    change ((1+3*(1/(p.q:ℚ)):ℚ):ℝ) = H p
    simp [H,ρ]

theorem ends_ok : a.ends p.q p.k = (sheet h).ends := by
  have all : (ExactSites.bins (4000*p.k)).all.toFinset = Finset.univ := by
    ext i
    exact iff_of_true (List.mem_toFinset.mpr ((ExactSites.bins _).cover i)) (Finset.mem_univ _)
  dsimp only [ends]
  rw [all]
  rfl

theorem cert : Rational (sheet h).fan.x ∧ Rational (sheet h).fan.y ∧
    ∀ i, ∃ s : ℚ, (s:ℝ) = (sheet h).fan.cut i :=
  ⟨⟨_,nrm_ok h⟩,⟨_,axis_ok⟩,fun i => ⟨_,cut_ok h i⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic.Angles
end
