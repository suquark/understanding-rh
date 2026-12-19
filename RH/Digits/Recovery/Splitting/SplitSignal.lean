module
public import RH.Digits.Recovery.Splitting.CopyStep
public import RH.Digits.Recovery.Geometry.ExactTips
public import RH.Digits.Recovery.Splitting.Pad
import all RH.Digits.Recovery.Splitting.Pad

/-! This gate computes both output columns. Its input is a finite table,
an integer at each label, two lists of rational positions and a scale.
The size of the new alphabet is calculated from the input column. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open DigitLabels ExactSites NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

structure Output (X A : Type) where
  E : Type
  data : Data E
  old : E → X
  value : E → A

variable {X A Y : Type} (d : Data X)

def Displays (u : Y ≃ X) (V : View Plane Y) := Shows (d.cols.map (Column.pull u)) V

def Output.Matches (s : Output X A) (f : Y → X) (V : View Plane Y) (z : Y → A) :=
  ∃ v : Y ≃ s.E, Displays s.data v V ∧
    (∀ y, s.old (v y) = f y) ∧ ∀ y, s.value (v y) = z y

def gate (u : X → ℤ) (a : ℚ) (L R : Finset Coord) : Output X (ℤ × ℤ) :=
  let p := Instruction.write a L R d.labels u
  ⟨X × Fin p.size,p.output d,Prod.fst,fun z => shares (u z.1) z.2.val⟩

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q h : ℝ} {V : View Plane Y} {s : Y ≃ X}

theorem gate_ok [Nonempty Y] (old : Displays d s V)
    (u : X → ℤ) (x : Y → 𝓞 K) (reads : ∀ y, u (s y) = chartIntegral K (x y))
    (P : Pad K Q h) (record : Pad.Prints K P x)
    (key : ∀ z, P.integerKey z = chartIntegral K z)
    {a : ℚ} (scale : (a:ℝ) = Q)
    {L R : Finset Coord} {A B : Finset Plane}
    (l : L.image point = A) (r : R.image point = B) :
    (gate d u a L R).Matches (s ∘ Prod.fst)
      (V.comap Prod.fst ⊔ (View.copies A Prod.snd ⊔
        View.copies B (fun z : Y × P.G => x z.1 - P.rep z.2)))
      (fun z : Y × P.G => (chartIntegral K (P.rep z.2),chartIntegral K (x z.1-P.rep z.2))) := by
  let p := Instruction.write a L R d.labels u
  have same : (fun t => P.integerKey (x (s.symm t))) = u := by
    funext t
    rw [key,← reads,Equiv.apply_symm_apply]
  have rows := record a scale (d.labels.change s.symm)
  simp only [Labels.change,List.map_map,Function.comp_def,same] at rows
  obtain ⟨b,ok⟩ := numbered (P:=P) x p (fun y => P.integerKey (x y)) rows
  have read (y : Y) : p.read d.labels (s y) = P.integerKey (x y) := by
    rw [key,← reads]
    exact Instruction.read_write ..
  let z := s.prodCongr b
  refine ⟨z,?_,fun _ => rfl,?_⟩
  · intro w e i
    have delta (i j : Y × P.G) : x i.1 - P.rep i.2 = x j.1 - P.rep j.2 ↔
        p.read d.labels (s i.1) - ((b i.2).val:ℤ) =
        p.read d.labels (s j.1) - ((b j.2).val:ℤ) := by
      rw [read,read,← (ok i.1 i.2).2,← (ok j.1 j.2).2,P.separates.eq_iff]
    exact attached (Frame.start d) s old p l r b _ delta w e i
  · intro u'
    change shares (u (s u'.1)) (b u'.2).val =
      (chartIntegral K (P.rep u'.2),chartIntegral K (x u'.1-P.rep u'.2))
    rw [reads,shares,← key,← key,← key]
    exact Prod.ext (ok u'.1 u'.2).1.symm (ok u'.1 u'.2).2.symm

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
