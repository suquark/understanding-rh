module
public import RH.Digits.Recovery.Splitting.CopyFlow
public import RH.Digits.Recovery.Splitting.Pad

/-! A recorded pad lists the same two integers as one execution of
the split formula. In particular there is exactly one label per index. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open NumberField DigitLabels

variable {K : Type} [Field K] {Q h : ℝ} {Y : Type} {P : Pad K Q h}

theorem numbered [Nonempty Y] (x : Y → 𝓞 K)
    (p : Instruction) (v : Y → ℤ)
    (rows : ∀ y, (P.inventory.all.map fun g =>
      (P.integerKey (P.rep g),P.integerKey (x y - P.rep g))) =
        (List.range p.size).map (shares (v y))) :
    ∃ b : P.G ≃ Fin p.size, ∀ y g,
      P.integerKey (P.rep g) = ((b g).val:ℤ) ∧
      P.integerKey (x y - P.rep g) = v y - ((b g).val:ℤ) := by
  have atRow (y : Y) (g : P.G) :
      ∃ i : Fin p.size, P.integerKey (P.rep g) = (i.val:ℤ) ∧
        P.integerKey (x y - P.rep g) = v y - (i.val:ℤ) := by
    have mem := List.mem_map_of_mem (f:=fun u =>
      (P.integerKey (P.rep u),P.integerKey (x y - P.rep u))) (P.inventory.cover g)
    rw [rows] at mem
    obtain ⟨i,hi,ok⟩ := List.mem_map.mp mem
    exact ⟨⟨i,List.mem_range.mp hi⟩,(congrArg Prod.fst ok).symm,(congrArg Prod.snd ok).symm⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  have val (g : P.G) : (P.integerKey (P.rep g)).toNat < p.size := by
    obtain ⟨i,hi,_⟩ := atRow y g
    simp [hi]
  let b := fun g : P.G => (⟨_,val g⟩ : Fin p.size)
  have index (g : P.G) : P.integerKey (P.rep g) = ((b g).val:ℤ) := by
    obtain ⟨i,hi,_⟩ := atRow y g
    simp [b,hi]
  have inj : Function.Injective b := by
    intro g l e
    have eq := P.separates ((index g).trans (by rw [e,index l]))
    simpa only [P.red_rep] using congrArg P.red eq
  have onto : Function.Surjective b := by
    intro i
    have mem := List.mem_map_of_mem (f:=shares (v y)) (List.mem_range.mpr i.isLt)
    rw [← rows] at mem
    obtain ⟨g,_,hg⟩ := List.mem_map.mp mem
    refine ⟨g, Fin.ext ?_⟩
    have e : P.integerKey (P.rep g) = (i.val:ℤ) := congrArg Prod.fst hg
    exact_mod_cast ((index g).symm.trans e)
  refine ⟨Equiv.ofBijective b ⟨inj,onto⟩,fun t g => ⟨index g,?_⟩⟩
  obtain ⟨i,hi,hx⟩ := atRow t g
  exact hx.trans (congrArg (v t - ·) (hi.symm.trans (index g)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
