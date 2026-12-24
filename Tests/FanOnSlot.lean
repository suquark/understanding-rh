import Tests.Support.Move
import RH.Digits.Holdings.WeightTableScale
import RH.Digits.Holdings.WeightThreeView
import Lean.Compiler.IR
open Lean
namespace UniformDigits.Weight.Table.Triple
open BinaryChoice (Geometry normal lo hi)
open BinaryCompute (Params Slot indices xRank yRank)
open OAI.NumberTheory.Transcendence.Tensor (Plane)
abbrev Site := ℚ × ℚ

/-- Write −L w ± 2 Z (−w₂,w₁), where w has maximum coordinate of
absolute value 1 for every nonzero normal p. -/
def tips (L Z : ℚ) (p : Site) : List Site :=
  let c := (max |p.1| |p.2|)⁻¹
  let x := c * p.1
  let y := c * p.2
  [(-L*x + 2*Z*(-y),-L*y + 2*Z*x),(-L*x - 2*Z*(-y),-L*y - 2*Z*x)]

/-- At β and then α, list the two separate pairs of tips for each cut. -/
def enumerate (L Z a b : ℚ) (k : Fin 4) : List Site :=
  let x : Site := (-a,1)
  let y : Site := (-b,1)
  match k with
  | 0 => tips L Z y
  | 1 => tips L Z (-y)
  | 2 => tips L Z x
  | 3 => tips L Z (-x)

noncomputable section
open scoped Classical

def lift (p : Site) : Plane := !₂[(p.1:ℝ),(p.2:ℝ)]
def image (ps : List Site) : Finset Plane := (ps.map lift).toFinset

def sites {D : OneBox.Layout} (G : Geometry D) (k : Fin 4) :=
  match k with
  | 0 => G.down 0 (hi G.fan)
  | 1 => G.up 0 (hi G.fan)
  | 2 => G.down 0 (lo G.fan)
  | 3 => G.up 0 (lo G.fan)

private theorem lift_neg (p : Site) : lift (-p) = -lift p := by
  ext i
  fin_cases i <;> simp [lift]

private theorem image_tips (L Z : ℚ) (p : Site) :
    image (tips L Z p) = BinaryChoice.tips L Z (lift p) := by
  let c := (max |p.1| |p.2|)⁻¹
  let x := c * p.1
  let y := c * p.2
  let w := BinaryChoice.normalScale (lift p) • lift p
  have a : lift (-L*x + 2*Z*(-y),-L*y + 2*Z*x) =
      -(L:ℝ) • w + (2*(Z:ℝ)) • BinaryChoice.transverse w := by
    ext i
    fin_cases i <;> simp [lift, x, y, c, w, BinaryChoice.normalScale, BinaryChoice.transverse]
  have b : lift (-L*x - 2*Z*(-y),-L*y - 2*Z*x) =
      -(L:ℝ) • w - (2*(Z:ℝ)) • BinaryChoice.transverse w := by
    ext i
    fin_cases i <;> simp [lift, x, y, c, w, BinaryChoice.normalScale, BinaryChoice.transverse]
  change image [(-L*x + 2*Z*(-y),-L*y + 2*Z*x),(-L*x - 2*Z*(-y),-L*y - 2*Z*x)] = _
  simp only [image, List.map_cons, List.map_nil, a, b]
  simp [BinaryChoice.tips, w]

theorem image_enumerate {D : OneBox.Layout} (G : Geometry D)
    (f : D.layout.Fan) (hq : D.q = 2) (b₀ : Bool)
    (dir : G.forward = b₀) (face : G.fan = if b₀ then f else BinaryChoice.Order.reverse f)
    (L Z a b : ℚ)
    (hL : (L:ℝ) = G.out 0) (hZ : (Z:ℝ) = OneFan.strength D 0)
    (ha : (a:ℝ) = lo f) (hb : (b:ℝ) = hi f) (k : Fin 4) :
    image (enumerate L Z a b (if b₀ then k else Fin.rev k)) = sites G k := by
  have hn (u : ℚ) : lift (-u,1) = normal u := by simp [lift,normal]
  cases b₀ <;> fin_cases k <;>
    simp only [Bool.false_eq_true,↓reduceIte,Fin.rev,Nat.reduceAdd,Nat.reduceSub,enumerate, image_tips, lift_neg, hn, ha, hb, hL, hZ,
      sites, Geometry.down, Geometry.up,dir,face,BinaryChoice.Order.move_true,
      BinaryChoice.Order.move_false,BinaryChoice.Order.reverse_lo _ hq,
      BinaryChoice.Order.reverse_hi _ hq,neg_neg]

end

set_option exponentiation.threshold 6000

private def mark (B i : ℕ) : ℚ :=
  if i ≤ BinaryCompute.nx B then
    (i - (BinaryCompute.nx B:ℚ))/(B:ℚ)^250 - 1/(B:ℚ)^200
  else
    (i - (BinaryCompute.nx B:ℚ) - 1)/(B:ℚ)^250 + 1/(B:ℚ)^200

/-- Measure both slopes from the two nearest endpoints.
The same fractions apply to every pair of bins at this digit. -/
def slopes (v : Params) (sign : Bool) (s : Slot v) : ℚ × ℚ :=
  let i := (xRank v sign (indices v s).1).val
  let j := (yRank v sign (indices v s).2).val
  let a := mark v.B i
  let d := mark v.B (j-1) - a
  let t := 1 - 1 / (v.q:ℚ)
  let e := 2 * (1 / (v.B:ℚ)^12)
  (a+(t-e)*d, a+(t+e)*d)

/-- The two signs have the same angular ranges. The slot number
selects the same pair of bins for both signs. Exchanging the inputs reverses the four physical records. -/
def onSlot (v : Params) (sign : Bool) (s : Slot v) (k : Fin 4) : List Site :=
  let ab := slopes v sign s
  enumerate (outLength v 0) (v.B^5000 : ℕ) ab.1 ab.2 (if sign then k else Fin.rev k)

private theorem cast_mark (v : Params) (i : ℕ) :
    (mark v.B i:ℝ) = BinaryChoice.mark v i := by
  unfold mark BinaryChoice.mark
  split <;> simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_pow]

theorem image_onSlot (v : Params) (sign : Bool) (s : Slot v) (k : Fin 4) :
    image (onSlot v sign s k) = sites (geo v sign s) k := by
  unfold onSlot
  have hq : (BinaryChoice.layout v).q = 2 := by
    change ((v.q:ℤ):ℝ) = 2
    rw [Int.cast_natCast,v.binary]
    norm_num
  refine image_enumerate _ (BinaryChoice.fan v sign (indices v s).1 (indices v s).2)
    hq sign rfl rfl _ _ _ _ ?_ ?_ ?_ ?_ _
  · rw [Rat.cast_natCast]
  · rw [Rat.cast_natCast,Nat.cast_pow]; rfl
  all_goals
    simp only [slopes, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow, cast_mark, lo, hi,
      Boxes.Layout.Fan.slope, OneBox.Layout.lowerFrac, OneBox.Layout.upperFrac,
      BinaryChoice.fan, BinaryChoice.bin, ite_eq_left (BinaryChoice.x_mid v sign _),
      ite_eq_left (BinaryChoice.y_mid v sign _)]
    rfl

end UniformDigits.Weight.Table.Triple

#print axioms UniformDigits.Weight.Table.Triple.image_onSlot

open UniformDigits in
run_cmd do
  let env ← getEnv
  for (root, n) in [(``Weight.Table.Triple.onSlot, 4), (``Weight.Table.Triple.enumerate, 5),
                    (``BinaryCompute.Seed.mask, 5), (``BinaryCompute.Seed.component, 5),
                    (``BinaryCompute.Seed.signal, 4)] do
    let some d := IR.findEnvDecl env root | throwError "no IR for {root}"
    let inputs := d.params.map (·.ty)
    let data := (inputs.filter (· != .erased)).size
    if data != n then throwError "wrong arity for {root} {repr inputs}"
    logInfo m!"{root} takes {data} arguments"
