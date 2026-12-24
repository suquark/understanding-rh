-- Modified for the v2 source cleanup. See NOTICE.
import RH.Digits.Holdings.BinaryChoiceLocal

/-! A local choice of sign for the second coordinate. Only the support
functions and the sites of one pair use it. A read is still taken in
the original view and the field and the price stay the same. -/

noncomputable section
namespace UniformDigits.BinaryChoice.Order
open OneFan (Point)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (Cell plane_inner)
open scoped RealInnerProductSpace

variable (b : Bool)

def turn : Point →+ Point where
  toFun p := (p.1, if b then p.2 else -p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    cases b <;> simp [add_comm]

@[simp] theorem twice (p : Point) : turn b (turn b p) = p := by
  cases b <;> simp [turn]

@[simp] theorem horizontal (s : ℝ) : turn b (s,0) = (s,0) := by simp [turn]

theorem radius (p : Point) : OneHold.radius (turn b p) = OneHold.radius p := by
  cases b <;> simp [OneHold.radius,turn]

def move (u : Plane) : Plane := vec (turn b (u 0,u 1))

theorem dot (u : Plane) (p : Point) : ⟪move b u,vec (turn b p)⟫ = ⟪u,vec p⟫ := by
  cases b <;> simp [plane_inner,move,turn,vec]

@[simp] theorem move_neg (u : Plane) : move b (-u) = -move b u := by
  ext i
  fin_cases i <;> cases b <;> simp [move,turn,vec]

@[simp] theorem move_false (a : ℝ) : move false (normal a) = -normal (-a) := by
  ext i
  fin_cases i <;> simp [move, turn, normal, vec]

theorem move_ne {u : Plane} (h : u ≠ 0) : move b u ≠ 0 := by
  intro e
  have h₀ := congrArg (fun v : Plane => v 0) e
  have h₁ := congrArg (fun v : Plane => v 1) e
  apply h
  ext i
  fin_cases i <;> cases b <;> simp [move,turn,vec] at h₀ h₁ ⊢ <;> assumption

variable {K I R Ω : Type*} [CommRing R] {m : ℕ} {q : ℤ}

private theorem flip_segment {h : Point → ℝ}
    (hseg : PositiveRead.Spoke (fun p => h (turn b p))) :
    PositiveRead.Spoke h := by
  obtain ⟨u,hu⟩ := hseg
  refine ⟨turn b u,fun p => ?_⟩
  have e := hu (turn b p)
  simp only [twice] at e
  cases b <;> simpa [turn] using e

def reads (H : PositiveRead.Rules K I q) :
    PositiveRead.Rules K I q where
  support U p := H.support U (turn b p)
  hull := H.hull
  support_hull U V p := H.support_hull U V (turn b p)
  read := H.read
  const := H.const
  localOp := H.localOp
  shrink hx h := H.shrink hx fun p => by simpa only [twice] using h (turn b p)
  merge := H.merge
  residue l := fun hx hy hz hu hl hr e h => H.residue l hx hy hz hu
    (flip_segment b hl) (flip_segment b hr) e fun p => by
      simpa only [twice] using h (turn b p)

variable {H : PositiveRead.Rules K I q}
def chart (g : OneHold.Plane H) : OneHold.Plane (reads b H) where
  seg v := g.seg (turn b v)
  project v p := by
    change H.support (g.seg (turn b v)) (turn b p) = _
    rw [g.project]
    cases b <;> simp [turn]
  nonneg U p := g.nonneg U (turn b p)
  held := g.held
  read := g.read

@[simp] theorem chart_axis (g : OneHold.Plane H) (s : ℝ) :
    (chart b g).seg (s,0) = g.seg (s,0) := by
  change g.seg (turn b (s,0)) = _
  rw [horizontal]

def tags (d : TagStep.Rules R Point Ω m) : TagStep.Rules R Point Ω m where
  F x j D := d.F x j (fun t p => D t (turn b p))
  zero hm := d.zero hm
  ordinary hm hx := d.ordinary hm hx
  add x y := d.add x y
  neg x := d.neg x
  lower hi hm x := d.lower hi hm x
  weak x f := d.weak x fun t p h => f t _ h
  meet x y f := d.meet x y fun t p h h' => f t _ h h'
  coarse x y f := d.coarse x y fun t p r h h' => by
    rw [_root_.map_add]
    exact f t _ _ h h'
  sharp hi hk hm x y x' y' f := d.sharp hi hk hm x y x' y' fun t p r h h' k => by
    rw [_root_.map_add]
    exact f t _ _ h h' k

theorem seed {g : OneHold.Plane H} {d : TagStep.Rules R Point Ω m}
    {φ : (I → ℤ) →+* R} (h : OneHold.Seed g d φ) :
    OneHold.Seed (chart b g) (tags b d) φ :=
  fun z => d.weak (h z) fun t p e => by simp only [reads, twice]; exact e

theorem cut {D : OneBox.Layout} {d : TagStep.Rules R Point Ω D.m}
    {x l r : R} (h : OneFan.Horizontal (D:=D) d x l r) :
    OneFan.Horizontal (D:=D) (tags b d) x l r :=
  ⟨h.sum,fun a => h.take a⟩

def reverse {D : Boxes.Layout} (f : D.Fan) : D.Fan where
  a₀ := -f.b₁
  a := -f.b
  b := -f.a
  b₁ := -f.a₀
  left := by rw [abs_neg]; exact f.right
  right := by rw [abs_neg]; exact f.left
  gap := by rw [neg_sub_neg]; exact f.gap
  lx := by rw [neg_sub_neg]; exact f.ly
  ly := by rw [neg_sub_neg]; exact f.lx

variable {D : OneBox.Layout} (f : D.layout.Fan)

theorem reverse_lo (hq : D.q = 2) :
    lo (D:=D) (reverse f) = -hi f := by
  simp only [lo,hi,Boxes.Layout.Fan.slope,OneBox.Layout.lowerFrac,OneBox.Layout.upperFrac,reverse,hq]
  ring

theorem reverse_hi (hq : D.q = 2) :
    hi (D:=D) (reverse f) = -lo f := by
  simp only [lo,hi,Boxes.Layout.Fan.slope,OneBox.Layout.lowerFrac,OneBox.Layout.upperFrac,reverse,hq]
  ring

variable {I' : Type} {J : PositiveRead.Rules Cell I' q}

theorem outside (support : ∀ U p, J.support U p = U.support (vec p))
    {U : Cell} {Z : ℝ} {S : Point → Prop} (hz : 0 ≤ Z)
    (bound : ∀ p, ¬ S p → Z * ‖vec (turn b p)‖ ≤ U.support (vec (turn b p))) :
    OneHold.Outside (reads b J) Z S U := by
  intro p hp
  change Z * OneHold.radius p ≤ J.support U (turn b p)
  rw [support, ←radius b p]
  exact (mul_le_mul_of_nonneg_left (radius_le_norm _) hz).trans (bound p hp)

theorem wall {L Z : ℝ} {u : Plane} {U : Cell}
    (hz : 0 ≤ Z) (hl : Z ≤ L) (hu : u ≠ 0)
    (held : (tips L Z (move b u) : Set Plane) ⊆ U)
    (p : Point) (h : ⟪u, vec p⟫ ≤ 0) :
    Z * ‖vec (turn b p)‖ ≤ U.support (vec (turn b p)) :=
  tips_bound hz hl (move_ne b hu) held _ (by rw [dot]; exact h)

end UniformDigits.BinaryChoice.Order
end
