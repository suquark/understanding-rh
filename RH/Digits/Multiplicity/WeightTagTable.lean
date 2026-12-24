import RH.Digits.Multiplicity.RowFrame
import RH.Digits.Rows.WeightCore
import RH.Digits.Multiplicity.OneFan

/-! Row n holds the two parts S n and -C n. At the terminal row
S is zero and no holding of C is assumed. The integer h counts the
retained powers of the label A in the subtotal. -/
namespace UniformDigits.Weight.Fan

open BinomialRow (mix)
open OneFan (Point Small Left Right Horizontal)
open TagStep (Rules)

variable {R Ω : Type*} [CommRing R] {D : OneBox.Layout}

structure Table (d : Rules R Point Ω D.m) (a : D.layout.Fan)
    (Γ : ℤ) (h : ℕ) (x y A lo hi : R) (S C : ℕ → R) : Prop where
  init : C 0 = y
  last : S D.r = 0
  rows : ∀ n ≤ D.r, mix ((Γ : R)*x+A) C n = S n
  above : ∀ n, 0 < n → n < D.r →
    d.F (-C n) 0 (fun _ p => Small D.layout.Z p ∨ RowGrid.Above D n (a.coord p))
  below : ∀ n, 0 < n → n < D.r →
    d.F (S n) 0 (fun _ p => Small D.layout.Z p ∨ RowGrid.Below D n (a.coord p))
  digit : d.F x 0 (fun _ p => Small D.layout.Z p ∨ Left a p)
  right : d.F y 0 (fun _ p => Small D.layout.Z p ∨ Right a p)
  label : d.F A 0 (fun _ p => Small D.layout.Z p ∨ Left a p)
  coeff : ∀ n k, d.F (factor D.m h x n * A^k) 0
    (fun _ p => Small D.layout.Z p ∨ Left a p)
  cut : Horizontal (D := D) d ((Γ : R)*x+A) lo hi
  one : d.F ((Γ : R)*x+A) 1 (fun _ p => ¬ D.box.Band p)

end UniformDigits.Weight.Fan
