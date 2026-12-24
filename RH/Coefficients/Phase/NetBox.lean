module
public import RH.Coefficients.Phase.NetSeed
public import RH.Coefficients.Net.BoxSwap
public import RH.Coefficients.Score.RawRows
public import RH.Coefficients.Family.SectorFamily

/-! Order all U rows before all Z rows. The extra taps then have
exactly the shape required by the two degree changes in the boxes. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Filter Paper Panel
open scoped Classical
variable {Ω : Type*} {G : Filter Ω} {R L X : Type} [CommRing R] {p : ℕ}

def Seed.power {T : Bose R L X} (s : Seed T p) (b : ℝ) :=
  Score.shift (-b) (s.A.rescale (p : ℝ))

def Seed.tail {T : Bose R L X} (s : Seed T p) (b : ℝ) :=
  Score.shift (-b) (s.B.rescale (p : ℝ))

variable (T : Bose R L X) (S : Finset (Seed T p))

def front (b : ℝ) := T.addRows (fun _ : S => (⟨0,-b⟩ : Pair))

def Seed.z (i : S) : Signal R L (X ⊕ S) := Signal.C i.val.x - Signal.var (.inr i)

def whole (b : ℝ) :=
  Score.Box.system (front T S b) (fun i : S => i.val.power b) (fun i : S => i.val.tail b)
    (Seed.z T S)

variable (b : ℝ) (hp : 0 < p)

private theorem shifted (c : Pair) : Score.shift (-b) c = c + ⟨0,-b⟩ := by
  ext <;> simp

attribute [local implicit_reducible] addRows addTaps masks Score.Box.system whole front

def rows (X I : Type) : ((X ⊕ I) ⊕ I) ≃ (X ⊕ Σ _ : I, Bool) where
  toFun
    | .inl (.inl x) => .inl x
    | .inl (.inr i) => .inr ⟨i,false⟩
    | .inr i => .inr ⟨i,true⟩
  invFun
    | .inl x => .inl (.inl x)
    | .inr ⟨i,false⟩ => .inl (.inr i)
    | .inr ⟨i,true⟩ => .inr i
  left_inv := by rintro ((x|i)|i) <;> rfl
  right_inv := by rintro (x|⟨i,_|_⟩) <;> rfl

private def taps (I : Type) : I ≃ (Σ _ : I, Unit ⊕ (Σ _ : Bool, Empty)) where
  toFun i := ⟨i,.inl ()⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,(_|⟨_,j⟩)⟩
    · rfl
    · exact Empty.elim j

private theorem sum_order {A : Type} [AddCommGroup A] (a : A) (f : Bool → A) :
    a - f false - f true = a - ∑ i, f i := by
  rw [Fintype.sum_bool,add_comm,← sub_sub]

private theorem rename_tap {I : Type} (i : I) (x : L → R) :
    Signal.rename (rows X I)
      (Signal.rename Sum.inl (Signal.C x - Signal.var (.inr i)) - Signal.var (.inr i)) =
      Signal.rename Sum.inl (Signal.C (X:=X) x) - ∑ c : Bool, Signal.var (.inr ⟨i,c⟩) := by
  have u : rows X I (.inl (.inr i)) = .inr ⟨i,false⟩ := rfl
  have z : rows X I (.inr i) = .inr ⟨i,true⟩ := rfl
  simp only [map_sub,Signal.rename_C,Signal.rename_var,u,z]
  exact sum_order (A:=Signal R L (X ⊕ Σ _ : I, Bool)) (Signal.C x) (fun c => Signal.var (.inr ⟨i,c⟩))

variable [Finite X] (F : Readout G R L)

theorem run_whole :
    Score.Box.aligned F (whole T S b)
      (T.masks (fun i : S => (i.val.mask hp).shift (-b)) (fun i => Signal.C i.val.x))
      (rows X S) := by
  let e := rows X S
  let g := Equiv.sumCongr (Equiv.refl T.I) (taps S)
  refine Score.Box.align F _ _ e g rfl ?_ ?_ ?_
  · rintro ((x|i)|i)
    · rfl
    · change (0 : Pair) + ⟨0,-b⟩ = ⟨0,-b⟩
      exact zero_add _
    · exact (shifted b (i.val.B.rescale p)).symm
  · rintro (k|i)
    · rfl
    · exact (shifted b (i.val.A.rescale p)).symm
  rintro (k|i)
  · change Signal.rename e (Signal.rename Sum.inl (Signal.rename Sum.inl (T.tap k))) =
      Signal.rename Sum.inl (T.tap k)
    simp only [Signal.rename_rename]
    exact congrArg (fun f => Signal.rename f (T.tap k)) (funext fun _ => rfl)
  exact rename_tap (X:=X) i i.val.x

omit [Finite X] in
theorem price_seeds {Y : Type} [Finite Y] (V : Bose R L Y) {t : ℝ} (hb : 0 ≤ b) (lo : Lower F t) (hi : Free F t) :
    F.run (V.masks (fun i : S => (i.val.mask hp).shift (-b)) (fun i => Signal.C i.val.x)) =
      F.run V + value G (bill (fun i : S => i.val.mask hp) t) := by
  let M (i : S) := (i.val.mask hp).shift (-b)
  let z (i : S) : Signal R L Y := Signal.C i.val.x
  have same : bill (fun i : S => i.val.mask hp) t = bill M t := by
    simp only [M, bill, Mask.dummy, Mask.shift_dummyProfile]
  rw [same]
  apply le_antisymm _ (family_lower F V M z lo)
  have upper := family_upper F V M z (fun _ => 0) (t:=t) (by
    intro Y _ U e _ i
    rw [add_zero, show Signal.rename e (z i) = Signal.C i.val.x from Signal.rename_C _ _]
    have center : U.Read (Signal.C i.val.x) 0 := by
      rw [←Pair.pl_zero]
      exact .tap (.center _)
    exact hi U (M i) center (i.val.shift_neg hp hb) (i.val.shift_nonpos hp hb))
  rwa [finsum_zero,add_zero] at upper

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
