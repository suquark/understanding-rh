module
public import RH.Bounds.PrimePowers.Transfer.Local
public import RH.Geometry.Width.Cell
import all RH.Digits.Recovery.Lower.Localize
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor NumberField Set
open scoped RealInnerProductSpace Classical
variable {K : Type} [Field K] {E : Type} {rows : RowSet E (𝓞 K)}

def horizon : Set Plane := {P | P 0 ∈ Icc (0.9:ℝ) 1.1}

def within (I : ClockSector) : Set Plane := horizon ∩ {z | I.interior z}

def elsewhere (I : ClockSector) : Set Plane := horizon ∩ {z | ¬ I.interior z}

/-- The polynomial arithmetic needed for the other factors. The leaves
are specific available rows. A product uses ordinary addition of points. -/
inductive FromRows (rows : RowSet E (𝓞 K)) : (E → 𝓞 K) → Set Plane → Prop
  | row {u x} (present : (u,x) ∈ rows) : FromRows rows x {z | ⟪u,z⟫ ≤ 3/4}
  | sum {x y F} : FromRows rows x F → FromRows rows y F → FromRows rows (x+y) F
  | smul {x F} (a : 𝓞 K) : FromRows rows x F → FromRows rows (a • x) F
  | mul {x y F H G} : FromRows rows x F → FromRows rows y H →
      (∀ u ∈ F, ∀ w ∈ H, u+w ∈ G) → FromRows rows (x*y) G
  | meet {x F H} : FromRows rows x F → FromRows rows x H → FromRows rows x (F ∩ H)
  | mono {x F H} : FromRows rows x F → F ⊆ H → FromRows rows x H
  | zero {F} : FromRows rows 0 F

lemma FromRows.cell {U : Cell} {x : E → 𝓞 K}
    (h : Listed rows U x) : FromRows rows x {z | U.support z ≤ 3/4} := by
  suffices all : ∀ J : Finset Plane, J.Nonempty → J ⊆ U.vertices →
      FromRows rows x {z | ∀ i ∈ J, ⟪i,z⟫ ≤ 3/4} by
    refine (all U.vertices U.vertices_nonempty le_rfl).mono ?_
    intro u hu
    simpa only [mem_ofPred_eq,U.support_eq,Finset.sup'_le_iff] using! hu
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    intro _ sub
    have first := FromRows.row (h i (sub (Finset.mem_insert_self i J)))
    by_cases empty : J = ∅
    · subst J
      simpa using first
    have rest := ih (Finset.nonempty_iff_ne_empty.mpr empty)
      (fun _ h => sub (Finset.mem_insert_of_mem h))
    refine (first.meet rest).mono ?_
    intro z hz j hj
    rcases Finset.mem_insert.mp hj with rfl|k
    · exact hz.1
    · exact hz.2 j k


lemma FromRows.pull {F : Type} {L : RowSet F (𝓞 K)} {f : F → E} (hf : restricts f rows L)
    {x : E → 𝓞 K} {G : Set Plane} (h : FromRows rows x G) :
    FromRows L (x ∘ f) G := by
  induction h with
  | row hr => exact .row (hf _ hr)
  | sum _ _ a b => exact a.sum b
  | smul c _ a => exact a.smul c
  | mul _ _ g a b => exact a.mul b g
  | meet _ _ a b => exact a.meet b
  | mono _ g a => exact a.mono g
  | zero => exact .zero

lemma FromRows.neg {x : E → 𝓞 K} {G : Set Plane} (h : FromRows rows x G) :
    FromRows rows (-x) G := by
  simpa using h.smul (-1)

lemma FromRows.total {I : Type*} {J : Finset I} {x : I → E → 𝓞 K} {G : Set Plane}
    (h : ∀ i ∈ J, FromRows rows (x i) G) : FromRows rows (∑ i ∈ J, x i) G :=
  Finset.sum_induction x (FromRows rows · G) (fun _ _ a b => a.sum b) .zero h

/-- Only the geometric separation for the two ordinary points is needed. -/
lemma adjust {M q : ℝ} {Ix Iy Iw : ClockSector} (hs : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000*q ≤ M) {w x y z : E → 𝓞 K}
    {U D : Cell} (hy : Listed rows U y)
    (hw : ∀ v : Plane, ¬ Iy.interior v → M^10 * ‖v‖ ≤ U.support v)
    (old : FromRows rows (w - x*y) (within Iw)ᶜ)
    (hd : Listed rows D (x - z)) (wd : ∀ u, M^10 * ‖u‖ ≤ D.support u) :
    FromRows rows (w - z*y) (within Iw)ᶜ := by
  have eq : w - z*y = (w - x*y) + (x - z)*y := by ring
  rw [eq]
  apply old.sum
  apply (FromRows.cell hd).mul (FromRows.cell hy)
  intro u hu v hv hp
  apply hs.separate hq hM (A:=u) (B:=v) ?_ ?_ hp.1.1 hp.2
  · exact (wd u).trans (hu.trans (by norm_num))
  · exact fun h => (hw v h).trans (hv.trans (by norm_num))

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
