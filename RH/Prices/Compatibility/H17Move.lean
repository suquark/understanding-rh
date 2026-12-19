module
public import RH.Prices.Compatibility.H17Translate

/-! All six tests read a common translated page. For the two tests using
a cold price, pull the cold price back with the finite translation test. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Filter
open Setting Real
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] (d : Desk K) (Z : Kit K)
    {δ : ℝ} (v : d.s) {B : Finset Plane}

abbrev translate (z : Plane) := Obj.map (K:=K) (· + z)

lemma move (i : Obj K Plane) (z : Plane) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z, |a.H (translate z i) - a.H i| ≤ δ :=
  d.need_fee Z (Watch.shift_close Z i z hd)

lemma move_test {q : LocalTest (Obj K Plane)} (z : Plane)
    (sub : ∀ i ∈ B, i+z ∈ d.S) (legal : AtPrime B v.val q) (hd : 0 < δ) :
    ∀ᶠ a in d.requests Z,
      q.loss v.val.resPrime.val a.H (a.P v ∘ translate z) ≤ δ := by
  cases legal with
  | one => simpa [LocalTest.loss,translate] using d.normalized Z v hd
  | bounds L T inc x nz top k eq =>
    have fresh : AtPrime d.S v.val (.bounds (translate z (ticket L T)) k) := by
      refine .bounds (L.map (· + z)) T ?_ x nz top k eq
      rw [Layout.supp_map]
      rintro _ ⟨i,h,rfl⟩
      exact sub i (inc h)
    filter_upwards [d.entry Z v (Finset.Subset.refl d.S) fresh (half_pos hd),
      d.move Z (ticket L T) z (half_pos hd)] with a pair shift
    unfold LocalTest.loss at pair ⊢
    simp only [Function.comp_apply]
    exact max_le ((max_le_iff.mp pair).1.trans (half_le_self hd.le))
      (by linarith only [(max_le_iff.mp pair).2,(abs_le.mp shift).2])
  | product L M T U t u =>
    have h := d.product Z v (ticket (L.map (· + z)) T) (ticket (M.map (· + z)) U)
      (Raw.obj_ne.mpr t) (Raw.obj_ne.mpr u) hd
    change ∀ᶠ a in d.requests Z,
      |a.P v (ticket ((L.prod M).map (· + z)) (tmul T U)) - _| ≤ δ
    rw [Layout.map_prod]
    exact h
  | scalar L T c t nz k ex => exact d.scalar Z v (L.map (· + z)) t nz ex hd
  | kernel L M T U t u f hf hi eq =>
    filter_upwards [d.kernel Z v (L:=L.map (· + z)) (M:=M.map (· + z)) t u
      (by rw [←Layout.map_prod]; exact hf.map _) hi eq hd] with a h
    exact sub_le_iff_le_add'.mpr h
  | binary L T U s _ inc hl t u h =>
    let g : Plane → Plane := (· + z)
    let tag := g ∘ (Subtype.val : s → Plane)
    have incl : (L.map g).supp ⊆ Set.range tag := by
      rw [Layout.supp_map]
      rintro _ ⟨i,m,rfl⟩
      exact ⟨⟨i,hl m⟩,rfl⟩
    filter_upwards [d.binary Z v tag (fun i => sub _ (inc i.property)) (L.map g) incl t u h (half_pos hd),
      d.move Z (sharedBit K s) z (half_pos hd)] with a test shift
    have same : translate z (sharedBit K s) = (Raw.label K tag Bool).obj := by
      change Obj.map g (Raw.label K (Subtype.val : s → Plane) (Fin 2)).obj = _
      rw [←Raw.map_obj, Raw.map_label, Raw.binary_label]
    rw [same] at shift
    apply sub_le_iff_le_add'.mpr
    exact test.trans (by
      change _ ≤ max (a.P v (ticket (L.map g) T)) (a.P v (ticket (L.map g) U)) +
        a.H (sharedBit K s) + δ
      linarith only [(abs_le.mp shift).2])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Desk
end
