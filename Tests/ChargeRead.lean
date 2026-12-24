import RH.Prices.WireGrid.Order.FlowCheck
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/- A single finite record carries all graded summands, even when
the placement identifies original sites. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorHeight TensorPrice
open scoped Classical
namespace WireTicketCheck
open WireTicket FiniteStock.Direct
variable {K S I : Type} [Field K] [NumberField K] [TensorHeight.Rows K]
    {Q B : Finset (Obj K S × ℚ)} {T : Obj K S} {r u : ℚ}

theorem extend (h : Sale Q r T u) (inc : Q ⊆ B) (f : S → I) :
    Sale (shifted f B) r (Obj.map f T) u := (h.mono inc).map f

theorem empty_domain [IsEmpty S] (h : Sale Q r T u) (f : S → Empty) :
    Sale (shifted f Q) r (Obj.map f T) u := h.map f

theorem common (f : S → I) (h : Sale Q r T u)
    {P W : Type} [Fintype P] (d : Tariff K W) (χ : P → I → W) (p : P)
    (idle : ∀ j, j ≠ p → ∃ w, χ j ∘ f = fun _ => w)
    (read : ∀ z ∈ Q, Affordable d (Obj.map (χ p ∘ f) z.1) ((z.2:ℝ)+1)) :
    Funded d χ r (Obj.map f T) (u:ℝ) := by
  obtain ⟨R,ok⟩ := sale_tap f (χ p) h read
  refine ⟨0,R,?_⟩
  intro n hn t i nz
  obtain ⟨live,off⟩ := ok n hn t i nz
  simp only [mul_zero,sub_zero]
  exact active_columns (χ:=χ) p live (fun j hj => off _ (idle j hj))

theorem sample_wire (K : Type) [Field K] [NumberField K] [TensorHeight.Rows K] (i j : S)
    {P : Type} [Fintype P] (d : Tariff K I) (χ : P → S → I)
    (read : ColumnCosts d χ (Raw.edge K i j (Fin 2)).obj (Real.sqrt 2)) :
    Funded d χ (1/3) (Raw.edge K i j (Fin 2)).obj (7/4) := by
  refine of_bit d χ i j ?_ read
  have h : Real.sqrt 2 ≤ (17:ℝ)/12 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  push_cast
  linarith only [h]

-- The connection between a cell and a fixed end is an actual bit.
-- Its two moves add exactly two rate charges.
open FiniteStock.Shifts FiniteStock.Shifts.Second in
example {ι : Type} [Fintype ι] {n : ℕ} (t : Ticket K ι I n) (A : Arms ι I)
    (e : ι × ι) (m : ℕ) :
    chargePair t A m e = (m+1:ℝ)*(A.bill t.table e:ℝ)+2*t.r := rfl

#print axioms sample_wire
#print axioms common
#print axioms extend
#print axioms empty_domain
end WireTicketCheck

open Lean

set_option maxHeartbeats 9500000 in
run_cmd do
  let env ← getEnv
  let rules := #[``Derives.localMap,``Derives.plus,``Derives.comp,``Derives.extend,
    ``Derives.join,``Derives.grid,``Derives.reduceAt,``Derives.place]
  let bridge := #[``FiniteStock.Direct.letter, ``FiniteStock.Shifts.Second.Cable.plugs_cost,
    ``FiniteStock.Direct.Funded.finish]
  let pfx := `OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
  let banned := #[`Cert,`Cert.sound,`CertifiedOrder,`CertifiedSpan,`Ready,`BlockTests,`aggregate,`Menu.R,`Menu.Allowed,
    `Menu.Trade,`tx_sum,`Derives.check].map (pfx ++ ·)
  for r in rules do
    unless (env.find? r).any (fun x => x matches .ctorInfo _) do
      throwError "missing finite constructor {r}"
  for start in #[rules,bridge] do
    let mut todo := start
    let mut seen : NameSet := {}
    let mut localCount : Nat := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == `sorryAx || n.toString.endsWith ".of_sound" then
        throwError "unexpected shortcut {n}"
      let some c := env.find? n | throwError "unresolved dependency {n}"
      if let some i := env.getModuleIdxFor? n then
        let source := env.header.moduleNames[i.toNat]!
        if #[`Init,`Lean,`Std,`Mathlib,`Batteries,`Aesop,`Qq,`ImportGraph,
            `ProofWidgets,`Plausible,`LeanSearchClient,`Lake,`Cli].any (·.isPrefixOf source) then
          continue
      localCount := localCount + 1
      for u in c.getUsedConstantsAsSet.toList do
        unless seen.contains u do todo := todo.push u
    if start == rules then
      for n in banned ++ bridge do
        if seen.contains n then throwError "forbidden constructor dependency {n}"
    else
      for n in [``FiniteStock.Shifts.Chart.tensor, ``FiniteStock.Shifts.Chart.cost, ``FiniteStock.Shifts.Second.Arms.bill,
          ``FiniteStock.Direct.sale_tap, ``FiniteStock.Direct.of_bit, ``FiniteStock.Direct.of_reserve,
          ``FiniteStock.Direct.coefficient, ``FiniteStock.Direct.plain, ``FiniteStock.Direct.reserve,
          ``FiniteStock.Direct.offset_bill, ``FiniteStock.Direct.active_columns,
          ``FiniteStock.Shifts.Second.Cable.connector, ``FiniteStock.Direct.ColumnCosts.mul] do
        unless seen.contains n do throwError "missing interpretation {n}"
    logInfo m!"{start.size} roots, {localCount} project declarations, checks passed"
