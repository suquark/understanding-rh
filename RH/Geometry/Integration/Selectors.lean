module
public import RH.Geometry.Integration.Pieces
@[expose] public noncomputable section
open Real Set
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
namespace ArcCost

namespace Pieces
variable {f g : Plane → ℝ}

lemma pair (p : Pair) : Pieces p := by
  intro D j a b ha h hb p'
  exact p' a b le_rfl h le_rfl p fun _ _ => rfl

lemma const (v : ℝ) : Pieces (fun _ => v) := by
  have e : (fun _ : Plane => v) = ((Pair.mk 0 v) : Plane → ℝ) := by ext; simp
  rw [e];exact pair _

lemma select (p : Pair) (hf : Pieces f) (hg : Pieces g) (strict : Bool) :
    Pieces (fun P => if (if strict then p P < 0 else p P ≤ 0) then f P else g P) := by
  intro D j a b ha h hb branch
  apply signs p j ha h hb
  intro c d i k l z
  have left (r : ∀ x ∈ Ioo c d, if strict then p (point 1 x) < 0 else p (point 1 x) ≤ 0) :
      D c d := by
    apply hf D j _ _ (ha.trans i) k (l.trans hb)
    intro w u a b e t z
    apply branch w u (i.trans a) b (e.trans l) t
    intro x hx; exact (ite_eq_left (r x (Ioo_subset_Ioo a e hx))).trans (z x hx)
  have right (r : ∀ x ∈ Ioo c d, ¬ (if strict then p (point 1 x) < 0 else p (point 1 x) ≤ 0)) :
      D c d := by
    apply hg D j _ _ (ha.trans i) k (l.trans hb)
    intro w u a b e t z
    apply branch w u (i.trans a) b (e.trans l) t
    intro x hx; exact (ite_eq_right (r x (Ioo_subset_Ioo a e hx))).trans (z x hx)
  rcases z with z|z|z
  · apply left
    intro x hx;split <;> linarith [z x hx]
  · cases strict
    · exact left (fun x hx => by simpa using (z x hx).le)
    · exact right (fun x hx => by simpa using (z x hx).ge.not_gt)
  · apply right
    intro x hx;split <;> linarith [z x hx]

lemma branch (hf : Pieces f) (hg : Pieces g) (F : ℝ → ℝ → ℝ)
    (step : ∀ p q : Pair, Pieces (fun P => F (p P) (q P))) :
    Pieces (fun P => F (f P) (g P)) := by
  intro D j a b ha h hb test
  apply hf D j a b ha h hb
  intro c d i k l p hp
  apply hg D j c d (ha.trans i) k (l.trans hb)
  intro w z cw wz zd q hq
  apply step p q D j w z ((ha.trans i).trans cw) wz (zd.trans (l.trans hb))
  intro u v wu uv vz t e
  apply test u v ((i.trans cw).trans wu) uv (vz.trans (zd.trans l)) t
  intro x hx
  dsimp;rw [← e x hx, hp x (Ioo_subset_Ioo (cw.trans wu) (vz.trans zd) hx),hq x (Ioo_subset_Ioo wu vz hx)]

lemma sup (hf : Pieces f) (hg : Pieces g) : Pieces (fun P => max (f P) (g P)) := by
  apply branch hf hg max
  intro p q
  simpa only [Bool.false_eq_true,ite_false,Pair.sub_apply,sub_nonpos,max_def] using
    select (p-q) (pair q) (pair p) false

lemma inf (hf : Pieces f) (hg : Pieces g) : Pieces (fun P => min (f P) (g P)) := by
  apply branch hf hg min
  intro p q
  simpa only [Bool.false_eq_true,ite_false,Pair.sub_apply,sub_nonpos,min_def] using
    select (p-q) (pair p) (pair q) false

lemma isPL (hf : IsPL f) : Pieces f := by
  induction hf with
  | pair p => exact pair p
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k

lemma pl (f : PL) : Pieces f := isPL f.prop

end Pieces

theorem measure_pl (f : PL) :
    circle (fun θ => f (point 1 θ)) (amount f) := (Pieces.pl f).admits.has
end ArcCost
