import RH.Digits.Fans.BinaryComputeSeed
import RH.Digits.Tables.WeightTablePair

/-! Raw choices at one position. A seed and an independent pair table
for every branch, slot and lane determine the signed integer sums. -/
namespace UniformDigits.Weight.Table
open BinaryCompute (Params Seed Slot nx ny seedZero)

abbrev Raw (v : Params) (n : ℕ) :=
  Seed v n × (Bool → Slot v → Fin n → Pair.D v)

variable {v : Params} {n : ℕ}

instance rawEnum (v : Params) (n : ℕ) : Fintype (Raw v n) :=
  @instFintypeProd _ _ (inferInstanceAs (Fintype (Seed v n)))
    (inferInstanceAs (Fintype (Bool → Slot v → Fin n → Pair.D v)))

def chosen (b : Bool) (k : Slot v) (l : Fin n) (i : Raw v n) : Pair.All v :=
  (i.1.start b k l, i.2 b k l)

def rawTerms (v : Params) (n : ℕ) : Terms v n (Raw v n) where
  count := nx v.B * ny v.B
  π i := i.1.π
  w b k l i := Pair.input v (chosen b k l i)
  t b k l i := Pair.fan v (chosen b k l i)

def rawZero (v : Params) (n : ℕ) : Raw v n := (seedZero v n, fun _ _ _ => Pair.zero v)

end UniformDigits.Weight.Table
