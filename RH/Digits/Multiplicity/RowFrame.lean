import RH.Digits.Multiplicity.RowGrid

/-! A frame for the same tag induction with the equally spaced physical lines.
At the target the last half-plane is closed. A failing first piece
would require the opposite strict inequality. -/
noncomputable section
namespace UniformDigits.RowGrid
open OneFan (Point)
variable (D : OneBox.Layout) {n : ℕ} {P Q : Point}

private theorem cost (g : Boxes.Params) (hq : g.Low Q) {z : ℝ} (hl : 1 < z) (hu : z ≤ 2) :
    Q.1 - z * Q.2 < (g.t - 4 * g.ρ)/g.r := by
  have h₁ : -Q.2 ≤ g.δ * (g.α / g.r) + g.ε := by
    linarith only [hq.1.2.2, mul_le_mul_of_nonneg_left hq.2 g.width]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hl.le)
  have h₃ := mul_le_mul_of_nonneg_right hu
    (add_nonneg (mul_nonneg g.width (div_nonneg g.start.le g.r_pos.le)) g.loss)
  calc
    _ ≤ g.α / g.r + 2 * (g.δ * (g.α / g.r) + g.ε) := by linarith only [h₂,h₃,hq.2]
    _ < (g.t - 4 * g.ρ)/g.r := by
      have hα : g.α ≤ 1 := by linarith only [g.left_margin, g.t_le, g.radius]
      have hr := g.r_pos
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hα g.width,g.left_margin,g.narrow,g.budget,g.loss,g.radius]

/-- Apply the slope at the original row to the entire displacement.
Only the point after adding the k factors needs ℓ ≥ 1−t−ρ. -/
private theorem displaced {k : ℕ} (h : OneTag.LowSum D.box.Low k Q)
    {z : ℝ} (hl : 1 < z) (hu : z ≤ 2) :
    Q.2 ≤ k * D.box.ε ∧ Q.1 - z * Q.2 ≤ k * ((D.box.t - 4*D.box.ρ)/D.r) := by
  induction h with
  | zero => simp
  | @add k q w _ hw ih =>
    simp only [Prod.fst_add,Prod.snd_add,Nat.cast_succ]
    constructor
    · linarith only [ih.1,hw.1.2.1]
    · have bound := cost D.box.p hw hl hu
      change w.1 - z*w.2 < (D.box.t - 4*D.box.ρ)/D.r at bound
      linarith only [ih.2,bound]

theorem advance {k : ℕ} (hn : n+k ≤ D.r) (hp : D.box.B (n+k) (P+Q))
    (hq : OneTag.LowSum D.box.Low k Q) :
    OneBox.Far P ∧ (Below D n P → Below D (n+k) (P+Q)) := by
  have e := hp.1
  obtain ⟨vertical,total⟩ := displaced D hq (gt D n) (cap D (by omega : n ≤ D.r))
  constructor
  · have v := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show k ≤ D.box.r by change k ≤ D.r; omega) : (k:ℝ) ≤ D.box.r) D.box.p.loss
    rw [Prod.snd_add] at e
    unfold OneBox.Far
    linarith only [e,vertical,v,D.box.p.budget,D.box.p.unit,D.box.p.rho_small,
      mul_le_mul_of_nonneg_right D.box.p.degree D.box.p.t_pos.le]
  intro hb
  have pay (l : ℕ) : (D.box.t - 4*D.box.ρ)/D.r ≤
      (angle D (l+1) - angle D l) * (P+Q).2 := by
    have gain : (D.box.t - 4*D.box.ρ)/D.r ≤ (D.box.θ (l+1) - D.box.θ l) * (P+Q).2 :=
      D.box.p.line_gain e l
    have extra_nonneg := mul_nonneg (lower D) (D.box.ell_pos e).le
    simp only [angle,Nat.cast_succ]
    linarith only [gain,extra_nonneg]
  have span (j : ℕ) : j * ((D.box.t - 4*D.box.ρ)/D.r) ≤
      (angle D (n+j) - angle D n) * (P+Q).2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith only [ih,pay (n+j)]
  have h := span k
  simp only [Below,Prod.fst_add,Prod.snd_add] at hb h ⊢
  linarith only [hb,total,h]

def closed (n : ℕ) (p : Point) := angle D n * p.2 ≤ p.1

theorem reserve (hb : D.box.B n P)
    (h : n = 0 ∧ D.box.Right P ∨ closed D n P) : D.box.reserve n P := by
  have he := hb.1
  unfold OneBox.Params.reserve
  rcases h with ⟨e,hr⟩|h
  · subst n
    simp only [Nat.cast_zero,zero_mul,add_zero]
    by_contra! hs
    have h1 : P.1 ≤ 1 := by linarith only [hs,D.box.p.t_pos,D.box.p.radius]
    linarith only [he,hs,hr.2,mul_le_mul_of_nonneg_left h1 D.box.p.width,
      D.box.p.narrow,D.box.p.radius]
  have phi : D.box.θ n * P.2 ≤ P.1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg n) (lower D))) (D.box.ell_pos he).le).trans h
  linarith only [he,D.box.above_reserve he n,phi,D.box.p.radius]

def frame : OneTag.Frame Point D.m D.r where
  Far := OneBox.Far
  B := D.box.B
  reserve := D.box.reserve
  Step := D.box.Step
  Low := D.box.Low
  Plus := D.box.Plus
  Right := D.box.Right
  Below := Below D
  Above := closed D
  Band := D.box.Band
  base := D.box.far
  step := D.box.step_bounds
  c_reserve _ := reserve D
  plus_band := D.box.plus_band
  low := advance D
  opp h := not_lt_of_ge h

def selected (P : Point) := D.selected P ∧ closed D D.r P

theorem on_sector {D : OneBox.Layout} (a : D.layout.Fan) (hs : OneFan.Strip D P) (ha : OneFan.Inside a P) :
    selected D (a.coord P) := by
  have lo := (a.side D.lowerFrac P).2.mpr ha.2.1.le
  have hi := (a.side D.upperFrac P).1.mpr ha.2.2.le
  refine ⟨D.target (P:=a.coord P) hs lo hi,?_⟩
  change angle D D.r * (a.coord P).2 ≤ P.1
  rw [exact_end,inv_mul_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le D.frac_range.2.2)]
  exact hi

variable {R Ω : Type*} [CommRing R] (d : TagStep.Rules R Point Ω D.m)
def tests {D : OneBox.Layout} (d : TagStep.Rules R Point Ω D.m) (a : D.layout.Fan) :=
  OneFan.simultaneous d a.coord {p : Point // selected D p}

def frames (Ω : Type*) (D : OneBox.Layout) :
    Ω × {p : Point // selected D p} → OneTag.Frame Point D.m D.r := fun _ => frame D

theorem target (Ω : Type*) :
    OneTag.Target (frames Ω D) (fun i => i.2.val) := by
  intro i n hm hn
  obtain ⟨hit,last⟩ := i.2.property
  have hp := D.box.ell_pos ((le_add_of_nonneg_right D.box.p.loss).trans hit.1)
  refine ⟨D.box.target_row (Q:=0) (by rwa [add_zero]) hm
    (neg_nonpos.mpr D.box.p.loss) D.box.p.loss,
    (mul_le_mul_of_nonneg_right (mono D hn) hp.le).trans last, ?_⟩
  intro _ p y hy he
  exact D.box.target_row (Q:=y) (by rw [he]; exact hit) hm hy.1 hy.2.1

end UniformDigits.RowGrid
end
