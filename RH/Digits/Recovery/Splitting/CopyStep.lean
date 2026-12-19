module
public import RH.Digits.Recovery.Splitting.CopyNumber
import all RH.Digits.Recovery.Splitting.Pad
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open NumberField DigitLabels ExactSites
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {X Y : Type} {V : View Plane Y}

theorem attached {G : Type} {A B : Finset Plane} {Z : Type}
    (s : Frame X) (u : Y ≃ s.E)
    (prev : Shows (s.data.cols.map (Column.pull u)) V)
    (p : Instruction) (l : p.left.image point = A) (r : p.right.image point = B)
    (b : G ≃ Fin p.size) (y : Y × G → Z)
    (delta : ∀ i j : Y × G, y i = y j ↔
      p.read s.data.labels (u i.1) - ((b i.2).val:ℤ) =
      p.read s.data.labels (u j.1) - ((b j.2).val:ℤ)) :
    Shows ((s.next p).data.cols.map (Column.pull (u.prodCongr b)))
      (V.comap Prod.fst ⊔ (View.copies A Prod.snd ⊔ View.copies B y)) := by
  let z := u.prodCongr b
  let a := s.data.labels.pair (Labels.fin p.size)
  let v := fun x : s.E × Fin p.size => p.read s.data.labels x.1 - (x.2.val:ℤ)
  have first : Shows ((s.data.cols.map (Column.pull Prod.fst)).map (Column.pull z))
      (V.comap Prod.fst) := by
    have old := prev.pull (Prod.fst : Y × G → Y)
    rw [List.map_map] at old ⊢
    exact old
  have left := (copies a Prod.snd (ordered p.left) A (by
    intro w
    rw [← l]
    simp only [ordered_mem,Finset.mem_image])).pull z
  have right := (copies a v (ordered p.right) B (by
    intro w
    rw [← r]
    simp only [ordered_mem,Finset.mem_image])).pull z
  change Shows (((s.data.cols.map (Column.pull Prod.fst)) ++
    (block a (ordered p.left) Prod.snd ++ block a (ordered p.right) v)).map (Column.pull z)) _
  rw [List.map_append,List.map_append]
  apply first.join
  refine Shows.join ?_ ?_
  · intro w i j
    rw [left]
    change (w ∈ A → b i.2 = b j.2) ↔ (w ∈ A → i.2 = j.2)
    rw [b.injective.eq_iff]
  · intro w i j
    rw [right]
    change (w ∈ B → v (z i) = v (z j)) ↔ (w ∈ B → y i = y j)
    rw [delta]
    rfl

variable {K : Type} [Field K] {Q h : ℝ}

theorem one [Nonempty Y] {s : Frame X} {f : Y → X} (old : s.Presents f V)
    {a : ℚ} (scale : (a:ℝ) = Q)
    (P : Pad K Q h) (x : Y → 𝓞 K) (print : Pad.Prints K P x)
    {A B : Finset Plane} (left : ExactSites.Printed A) (right : ExactSites.Printed B) :
    ∃ p : Instruction, (s.next p).Presents (f ∘ Prod.fst)
      (V.comap Prod.fst ⊔ (View.copies A Prod.snd ⊔
        View.copies B (fun z : Y × P.G => x z.1 - P.rep z.2))) := by
  obtain ⟨u,back,prev⟩ := old
  obtain ⟨L,l⟩ := left
  obtain ⟨R,r⟩ := right
  let v := fun e => P.integerKey (x (u.symm e))
  let p := Instruction.write a L R s.data.labels v
  have rows := print a scale (s.data.labels.change u.symm)
  simp only [Labels.change,List.map_map] at rows
  obtain ⟨b,ok⟩ := numbered (P:=P) x p (fun y => P.integerKey (x y)) rows
  refine ⟨p,u.prodCongr b,fun y => back y.1,attached s u prev p l r b _ ?_⟩
  intro i j
  have same (t : Y × P.G) : p.read s.data.labels (u t.1) = P.integerKey (x t.1) := by
    simp only [p,Instruction.read_write,v,Equiv.symm_apply_apply]
  rw [same i,same j,← (ok i.1 i.2).2,← (ok j.1 j.2).2, P.separates.eq_iff]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
