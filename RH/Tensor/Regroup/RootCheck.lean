module
public import RH.Tensor.Regroup.Rotation
import all RH.Tensor.Planar.DiskPanel
import all RH.Tensor.Regroup.Rotation

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function

namespace Map.RootCheck
variable {M : ℕ} {V : Type} [Finite V] {G : Map V}
    {t : V → Option (Fin 1)} {c : V → Label M}

/-- The canonical tree is present even on a part which fails the disk
test. Nonemptiness forces a root, and a unique root forces connectivity. -/
public theorem rootStep (hc : Valid G t c) (hne : Nonempty V)
    (hr : Subsingleton {v // t v = some 0}) :
    G.Preconn ∧ (∃! v, t v = some 0) ∧
    Injective (fun v => PanelChecker.name (c v).1) ∧ Nat.card V ≤ M := by
  obtain ⟨v⟩ := hne
  have tree := (PanelChecker.checked (G := G) (r := PanelChecker.root ∘ t)
    (fun w => (show PanelChecker.Packed M 1 from (c w).1).1)
    (fun w => (fill hc w).names)).1
  obtain ⟨r,er,_⟩ := tree.reached v
  have e : t r = some 0 := by simpa [PanelChecker.root] using er
  have hu : ∃! w, t w = some 0 :=
    ⟨r,e,fun w hw => congrArg Subtype.val (hr.1 ⟨w,hw⟩ ⟨r,e⟩)⟩
  exact ⟨tree.preconn (PanelChecker.root_unique t hu), hu, names_size hc hu⟩

end Map.RootCheck

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
