import RH.Digits.Depth.BinaryDepthFan
import RH.Digits.Depth.BinaryDepthMove
import RH.Digits.Depth.BinaryConvexPL

/-!
Use the probe model's PL penalties to split the two words in
the common fan. A single formal part of a packet is chosen before specifying
any pair in which that packet occurs.
-/

namespace UniformDigits.BinaryDepth
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Probes
open BinarySquare BinaryConvex BinaryProfile
noncomputable section

variable {E : Type} {n m : ℕ} {V : View Plane E} {D : Depth 2 E}

private theorem disjoint (f g : PL) (P : Plane) :
    min ((f - (f ⊓ g) : PL) P) ((g - (f ⊓ g) : PL) P) ≤ 0 := by
  simp only [PL.sub_apply, PL.inf_apply]
  rcases le_total (f P) (g P) with a|a
  · rw [min_eq_left a, sub_self]; exact min_le_left ..
  · rw [min_eq_right a, sub_self]; exact min_le_right ..

/- Only the input signal, its holding and its two intended profiles
specify the new indeterminate. The fallback is never used when the
input mask is available. -/
open scoped Classical in
def piece (D : Depth 2 E) (x : E → ZMod 2) (f g : PL) : D.A :=
  if h : D.Has (D.ι x) (f ⊓ g : PL) then
    (D.split h (f - (f ⊓ g)) (g - (f ⊓ g)) (disjoint f g)).1
  else 0

theorem piece_spec {x : E → ZMod 2} {f g : PL} (h : D.Has (D.ι x) (f ⊓ g : PL)) :
    D.Has (piece D x f g) f ∧ D.Has (D.ι x - piece D x f g) g := by
  rw [piece, dite_eq_left h]
  obtain ⟨_,hl,hr⟩ := D.split h (f-(f ⊓ g)) (g-(f ⊓ g)) (disjoint f g)
  exact ⟨hl.mono fun P => by rw [PL.sub_apply]; linarith,
    hr.mono fun P => by rw [PL.sub_apply]; linarith⟩

def sCoord : PL := ⟨fun P => P 0, by
  convert IsPL.pair ⟨PiLp.single 2 (0 : Fin 2) (1 : ℝ), 0⟩ using 1
  ext
  simp [EuclideanSpace.inner_single_left]⟩

def mainPL (B : ℕ) (hb : 16 ≤ B) (K : Cell) : PL :=
  gamma B • (K.support ⊔ psiPL B hb sCoord)

def restPL (B : ℕ) (K : Cell) : PL :=
  gamma B • (K.support ⊔ (B:ℝ)^20 •
    ((0 : PL) ⊔ ((sCoord - PL.const 1) ⊓ (PL.const 2 - sCoord))))

variable {B : ℕ} (hb : 16 ≤ B)

theorem main_eval (K : Cell) (P : Plane) : mainPL B hb K P =
    scaled (gamma B) (fun u => max (weight K u) ((atBase B hb).line u)) P := by
  rw [mainPL, PL.smul_apply, PL.sup_apply, psiPL_apply, scaled, weight_eval]
  rfl

theorem rest_eval (B : ℕ) (K : Cell) (P : Plane) : restPL B K P =
    scaled (gamma B) (fun u => max (weight K u) (padding ((B:ℝ)^20) u)) P := by
  rw [scaled, weight_eval]
  rfl

abbrev depth (D : Depth 2 E) := rules D (gamma_pos B hb).le

theorem split {x : E → ZMod 2} {K : Cell}
    (h : (depth hb D).read (D.ι x) (fun u => min (max (weight K u) ((atBase B hb).line u))
      (max (weight K u) (padding ((B:ℝ)^20) u)))) :
    (depth hb D).read (piece D x (mainPL B hb K) (restPL B K))
      (fun u => max (weight K u) ((atBase B hb).line u)) ∧
    (depth hb D).read (D.ι x - piece D x (mainPL B hb K) (restPL B K))
      (fun u => max (weight K u) (padding ((B:ℝ)^20) u)) := by
  have a : D.Has (D.ι x) (mainPL B hb K ⊓ restPL B K : PL) := by
    refine D.mono h fun P => ?_
    rw [PL.inf_apply, main_eval, rest_eval, scaled, scaled, scaled,
      mul_min_of_nonneg _ _ (gamma_pos B hb).le]
  exact ⟨(piece_spec a).1.mono (fun P => (main_eval hb K P).ge),
    (piece_spec a).2.mono (fun P => (rest_eval B K P).ge)⟩

/-- The row carries actual columns and effective cells. The same
view supplies one tenth of the effective support in every model. -/
structure Rows {p : BinarySquare.Profile} (G : Grid p) (bin : Fin m → Bin)
    (n : ℕ) (V : View Plane E) where
  cell : Fin m → Cell
  val : Fin m → Fin n → E → ZMod 2
  supplied : ∀ i l (D : Depth 2 E), D.Supports V →
    D.Has (D.ι (val i l)) (fun P => (1/10:ℝ) * (cell i).support P)
  walls : Wall G bin cell

namespace Rows

variable {bin : Fin m → Bin}

def word {p : BinarySquare.Profile} {G : Grid p} (X : Rows G bin n V) : Word E n :=
  fun e i => ∑ j, X.val j i e

variable {hb} (X : Rows (grid B hb) bin n V) (hs : D.Supports V) (i : Fin n)

def raw : Raw (depth hb D) (atBase B hb) ((B:ℝ)^20) where
  n := m
  v j := D.ι (X.val j i)
  z j := piece D (X.val j i) (mainPL B hb (X.cell j)) (restPL B (X.cell j))
  h j := weight (X.cell j)
  nonneg j _ := (X.cell j).support_nonneg_apply _
  held j := by
    refine (X.supplied j i D hs).mono ?_
    intro P
    rw [scaled, weight_eval]
    refine mul_le_mul_of_nonneg_right ?_ ((X.cell j).support_nonneg_apply _)
    rw [gamma]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [slack (base_ge B hb) 0 60 (by decide)]
  separate := X.walls.separate
  cut _ := split hb

theorem raw_eq : (X.raw hs i).val = D.ι (fun e => X.word e i) := by
  change (∑ j, D.ι (X.val j i)) = _
  rw [← map_sum]
  congr 1
  funext e
  rw [Finset.sum_apply]
  rfl

end Rows

end
end UniformDigits.BinaryDepth
