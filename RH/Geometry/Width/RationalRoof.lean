module
public import RH.Geometry.Width.StraightLine

/-! A row (x,y) represents the line x+t y. The only candidate changes of
the largest line are the rational intersections of two nonparallel lines.
A multiple intersection is stored only once. -/
@[expose] public section
namespace RationalWidth

abbrev Point := Fin 2 → ℚ
abbrev Sites := Finset Point

def opposite (s : Sites) : Sites := s.image (fun x => -x)
lemma opposite_nonempty {s : Sites} (h : s.Nonempty) : (opposite s).Nonempty := h.image _
def crossings (s : Sites) : Finset ℚ :=
  (s.product s).image fun p => (p.1 0 - p.2 0) / (p.2 1 - p.1 1)

def line (p : Point) (t : ℚ) : ℚ := p 0 + p 1*t

variable {s : Sites} (hs : s.Nonempty)

def peak (t : ℚ) := s.sup' hs (fun p => line p t)

def active (t : ℚ) := s.filter (fun p => line p t = peak hs t)

theorem active_exists (t : ℚ) : (active hs t).Nonempty := by
  obtain ⟨p,hp,ep⟩ := Finset.exists_mem_eq_sup' hs (fun p => line p t)
  exact ⟨p, Finset.mem_filter.mpr ⟨hp,ep.symm⟩⟩

def halfJump (t : ℚ) : ℚ :=
  ((active hs t).sup' (active_exists hs t) (fun p => p 1) -
    (active hs t).inf' (active_exists hs t) (fun p => p 1)) / 2

theorem halfJump_nonneg (t : ℚ) : 0 ≤ halfJump hs t := by
  obtain ⟨p,hp⟩ := active_exists hs t
  exact div_nonneg (sub_nonneg.mpr ((Finset.inf'_le (fun p => p 1) hp).trans
    (Finset.le_sup' (fun p => p 1) hp))) (by norm_num)

def intercept : ℚ := peak hs 0 - ∑ t ∈ crossings s, halfJump hs t * |t|

noncomputable section
open Filter Topology

def tilt (p : Point) (x : ℝ) := (p 0:ℝ) + (p 1:ℝ)*x

def roof (x : ℝ) := s.sup' hs (fun p => tilt p x)

lemma cast_line (p : Point) (t : ℚ) : (line p t : ℝ) = tilt p t := by
  simp [line,tilt]

lemma cast_peak (t : ℚ) : (peak hs t : ℝ) = roof hs t := by
  obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup' hs (fun p => line p t)
  refine le_antisymm ?_ (Finset.sup'_le hs _ ?_)
  · unfold peak
    rw [e,cast_line]
    exact Finset.le_sup' (fun q => tilt q (t:ℝ)) hp
  intro q hq
  rw [←cast_line]
  exact_mod_cast Finset.le_sup' (fun p => line p t) hq

def onTop (t : ℝ) : Sites := by
  classical
  exact s.filter (fun p => tilt p t = roof hs t)

lemma onTop_nonempty (t : ℝ) : (onTop hs t).Nonempty := by
  obtain ⟨p,hp,ep⟩ := Finset.exists_mem_eq_sup' hs (fun p => tilt p t)
  exact ⟨p, Finset.mem_filter.mpr ⟨hp,ep.symm⟩⟩

lemma onTop_rat (t : ℚ) : onTop hs t = active hs t := by
  classical
  ext p
  simp [onTop,active,← cast_peak,← cast_line]

end
end RationalWidth
