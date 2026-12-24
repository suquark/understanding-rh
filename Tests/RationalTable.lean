import RH.Prices.WireGrid.Second.EndSupply
import Lean
open Lean OAI.NumberTheory.Transcendence.Schanuel TensorPrice FiniteStock.WireGrid

-- Inspect the complete imported environment here.  No price proof or
-- auxiliary theorem is loaded to check a claim about its own input.
run_cmd do
  let env ← Lean.getEnv
  let mut project := #[]
  for n in env.header.moduleNames do
    if (`RH).isPrefixOf n || n == `FarSupply || n == `FarData || n == `WireNode then project := project.push n
  logInfo m!"local imports {project}"
  let parentName := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
  for n in [`Cert, `Cert.sound, `CertifiedOrder, `CertifiedSpan, `Ready, `BlockTests, `aggregate, `Menu, `Menu.R,
            `Menu.Allowed, `Menu.Trade, `tx_sum, `Derives, `Derives.check] do
    if env.contains (parentName ++ n) then throwError "unexpected dependency {n}"
  for n in [`Certified.Query, `ShortFit.Sheet, `InsertRows.Rows] do
    if env.contains n then throwError "unexpected import {n}"

open FiniteStock.Far
open scoped Classical

open FiniteStock.Shifts FiniteStock.Shifts.Second
section
variable {ι I K S : Type} [Field K] [Fintype ι] {n : ℕ}
example (A : Arms ι I) (j : Option I) (e : ι × ι) :
    A.rho j (e,false) + A.rho j (e,true) ≤ A.cap e := A.joint j e
example (A : Arms ι I) (R : Chart ι I n) (e : ι × ι) :
    A.bill R e = ((Fintype.card (ι × ι):ℚ)-1)*A.cap e +
      A.rho (some (R.left e)) (e,false) + A.rho (some (R.right e)) (e,true) := rfl
example (E : List (ι × ι)) (g : End ι → I) :
    ends E g = E.map (fun e => (g (e,false),g (e,true))) := rfl
-- Check each class of powers, including coincident placements.
variable (t : Inputs K ι I n) (A : Arms ι I) (f : Base ι I → S)
example (V : Set (Obj K S)) (ρ : ℚ) :
    Supply t A f V ρ ↔ ∀ j : Item t, (factor t f j)^⌈ρ / amount t A j⌉₊ ∈ V := Iff.rfl
example (w : Input t) :
    amount t A (.inl w) = w.1.val.2+1 ∧
    amount t A (.inr (.inl w)) = t.b*(w.1.val.2+t.τ/2) := ⟨rfl,rfl⟩
example (x y : I) : amount t A (.inr (.inr (.inl (x,y)))) = t.table.wire x y - t.r := rfl
example (x : Option I) (e : End ι) : amount t A (.inr (.inr (.inr (x,e)))) = A.rho x e ∧
    factor t f (.inr (.inr (.inr (x,e)))) =
      (Raw.edge K (f (.inl x)) (f (.inr e)) (Fin 2)).obj := ⟨rfl,rfl⟩
end

#print axioms FiniteStock.Shifts.Second.Supply
#print FiniteStock.Shifts.Second.Supply
#print FiniteStock.Shifts.Second.Arms.bill
