module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Corrections.Geometry.Frame
public import RH.Digits.Recovery.Splitting.Basic

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

/-- Input coordinates are rational approximations, measured in mesh units from L. -/
@[expose] public def position (u : ℚ) : ℕ := ⌊u - 1/2⌋₊

/-- The opening cut has index a and the closing cut has index d+2. -/
@[expose] public def pair (u v : ℚ) : ℕ × ℕ :=
  (position u, max (position u) (position v))

public inductive Edge where
  | mesh | opening | closing
  deriving DecidableEq, Repr

/-- If a=d the cut a+1 is assigned to the opening. -/
@[expose] public def edge (a d i : ℕ) : Edge :=
  if i = a ∨ i = a+1 then .opening
  else if i = d+1 ∨ i = d+2 then .closing
  else .mesh

@[expose] public def output {n : ℕ} (a d : ℕ) : Fan.Bin n → Bool
  | .mid i => decide (a ≤ i.val ∧ i.val < d+2)
  | _ => false

@[expose] public noncomputable section
variable {p : Params}

def mesh (p : Params) (i : ℕ) := L p + (i:ℝ) * δ p

lemma mesh_mono (p : Params) : Monotone (mesh p) := by
  have hd : 0 < δ p := by linarith only [rates p]
  intro i j h
  unfold mesh
  gcongr

lemma mesh_end (p : Params) : mesh p (4000*p.k) = H p := by
  unfold mesh δ
  push_cast
  linarith only [two_k_mul_a p, rates p]

/-- The open and close sector times are named exactly. Only the grid indices
used for listing and classifying cells come from rational data. -/
def located (c : Frame p) (a d i : ℕ) : ℝ :=
  match edge a d i with
  | .opening => c.openTime
  | .closing => c.closeTime
  | .mesh => mesh p i

structure Located (c : Frame p) (a d : ℕ) : Prop where
  start : 0 < a
  order : a ≤ d
  stop : d+2 < 4000*p.k
  left : mesh p a ≤ c.openTime ∧ c.openTime ≤ mesh p (a+2)
  right : mesh p d ≤ c.closeTime ∧ c.closeTime ≤ mesh p (d+2)

lemma location_of_rat (p : Params) (x : ℝ) (u : ℚ) (hx : 1 + ρ p/2 ≤ x)
    (hu : |(u:ℝ) * δ p - (x - L p)| ≤ δ p/2) :
    mesh p (position u) ≤ x ∧ x ≤ mesh p (position u+2) := by
  have hd : 0 < δ p := by linarith only [rates p]
  have hu' := abs_le.mp hu
  have h0 : 0 ≤ u - 1/2 := by
    have : 0 ≤ ((u:ℝ)-1/2)*δ p := by linarith only [hx,hu'.1,rates p]
    have : 0 ≤ (u:ℝ)-1/2 := nonneg_of_mul_nonneg_left this hd
    rw [←Rat.cast_le (K := ℝ)]
    push_cast
    exact this
  have lo : (position u : ℝ) ≤ (u:ℝ)-1/2 := by
    have := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le h0)
    push_cast at this
    exact this
  have hi : (u:ℝ)-1/2 < (position u:ℝ)+1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr (Nat.lt_floor_add_one (u-1/2))
    push_cast at this
    exact this
  unfold mesh
  push_cast
  constructor <;> linarith only [hu'.1,hu'.2,mul_le_mul_of_nonneg_right lo hd.le,
    mul_lt_mul_of_pos_right hi hd]

lemma locate (c : Frame p) {u v : ℚ}
    (hu : |(u:ℝ) * δ p - (c.openTime - L p)| ≤ δ p/2)
    (hv : |(v:ℝ) * δ p - (c.closeTime - L p)| ≤ δ p/2) :
    Located c (pair u v).1 (pair u v).2 := by
  have ho := c.output_times
  have left := location_of_rat p c.openTime u ho.1 hu
  have rc := location_of_rat p c.closeTime v (ho.1.trans ho.2.1.le) hv
  have right : mesh p (max (position u) (position v)) ≤ c.closeTime ∧
      c.closeTime ≤ mesh p (max (position u) (position v)+2) := by
    constructor
    · rcases le_total (position u) (position v) with h | h
      · rw [max_eq_right h]; exact rc.1
      · rw [max_eq_left h]; exact left.1.trans ho.2.1.le
    · exact rc.2.trans (mesh_mono p (Nat.add_le_add_right (le_max_right ..) _))
  refine ⟨?_,le_max_left ..,?_,left,right⟩
  · change 0 < position u
    by_contra! h
    have h0 := left.2
    rw [Nat.eq_zero_of_le_zero h,mesh] at h0
    norm_num at h0
    linarith only [ho.1,h0,rates p]
  · change max (position u) (position v)+2 < 4000*p.k
    by_contra! h
    have hm := mesh_mono p h
    rw [mesh_end] at hm
    have h1 := right.1
    unfold mesh at hm h1
    push_cast at hm h1
    linarith only [ho.2.2,h1,hm,rates p]

namespace Located
variable {c : Frame p} {a d : ℕ} (h : Located c a d)
include h

lemma mono : Monotone (located c a d) := by
  have ho := h.order
  apply monotone_nat_of_le_succ
  intro i
  unfold located edge
  split_ifs <;> dsimp
  all_goals first
    | exact le_rfl
    | exact c.output_times.2.1.le
    | exact h.left.2.trans (mesh_mono p (by omega))
    | exact h.right.2.trans (mesh_mono p (by omega))
    | exact (mesh_mono p (by omega)).trans h.left.1
    | exact (mesh_mono p (by omega)).trans h.right.1
    | exact mesh_mono p i.le_succ
    | omega

lemma bounds (i : ℕ) :
    mesh p (i-2) ≤ located c a d i ∧ located c a d i ≤ mesh p (i+2) := by
  unfold located edge
  split_ifs <;> dsimp
  · exact ⟨(mesh_mono p (by omega)).trans h.left.1,
      h.left.2.trans (mesh_mono p (by omega))⟩
  · exact ⟨(mesh_mono p (by omega)).trans h.right.1,
      h.right.2.trans (mesh_mono p (by omega))⟩
  · exact ⟨mesh_mono p (by omega), mesh_mono p (by omega)⟩

lemma track (i : ℕ) :
    mesh p (i-2) ≤ located c a d i ∧
      located c a d (i+1) ≤ mesh p (i-2) + 5*δ p := by
  refine ⟨(h.bounds i).1, (h.bounds (i+1)).2.trans ?_⟩
  have hi : ((i+1+2:ℕ):ℝ) ≤ ((i-2:ℕ):ℝ)+5 := by
    exact_mod_cast (show i+1+2 ≤ i-2+5 by omega)
  have hd : 0 ≤ δ p := by linarith only [rates p]
  unfold mesh
  linarith only [mul_le_mul_of_nonneg_right hi hd]

lemma zero : located c a d 0 = L p := by
  have hs := h.start
  simp [located, edge, hs.ne, mesh]

lemma last : located c a d (4000*p.k) = H p := by
  have ho := h.order
  have hs := h.stop
  unfold located edge
  split_ifs <;> first | omega | exact mesh_end p

lemma close : located c a d (d+2) = c.closeTime := by
  have ho := h.order
  unfold located edge
  split_ifs <;> first | omega | rfl

omit h in
lemma open_eq : located c a d a = c.openTime := by
  simp [located,edge]

end Located
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
