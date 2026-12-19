module
public import RH.Bounds.PrimePowers.High.Statement
public import RH.Bounds.PrimePowers.Readout.Read
public import RH.Coefficients.Phase.Basic

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes
@[expose] public noncomputable section

variable {R L X Y : Type} [CommRing R]

/-- Copy the same finite sequence of mask operations after an embedding.
No extra quote or choice of precision is needed. -/
lemma Bose.Path.replay {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε : ℝ}
    (h : T.Path U e ε) {Z : Type} {S : Bose R L Z} {f : X → Z} (hf : T.Embeds S f) :
    ∃ (W : Type) (V : Bose R L W) (g : Z → W) (k : Y → W),
      S.Path V g ε ∧ U.Embeds V k := by
  induction h generalizing Z with
  | refl _ h => exact ⟨_,_,_,_,.refl _ h,hf⟩
  | mask M hr h b => exact ⟨_,_,_,_,.mask M (hf.read hr) h b,hf.mask M _⟩
  | trans h h' ih ih' =>
    obtain ⟨_,_,_,_,p,E⟩ := ih hf
    obtain ⟨_,_,_,_,p',E'⟩ := ih' E
    exact ⟨_,_,_,_,p.trans p',E'⟩

namespace Activation
namespace Sensors

abbrev slot (S : Sensors R L) := Empty ⊕ Σ i, (S.masks i).Y

def old (S T : Sensors R L) : slot S → slot (S ++ T)
  | .inl e => e.elim
  | .inr ⟨i,y⟩ => .inr ⟨.inl i,y⟩

omit [CommRing R] in
lemma old_inj (S T : Sensors R L) : Function.Injective (old S T) := by
  rintro (e|⟨i,y⟩) (e'|⟨j,z⟩)
  · exact e.elim
  · exact e.elim
  · exact e'.elim
  · have : i = j → (Sum.inr ⟨i,y⟩ : slot S) = Sum.inr ⟨j,z⟩ := by
      rintro rfl
      have : y = z := Subsingleton.elim _ _
      cases this
      rfl
    intro h
    apply this
    exact Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj h))

lemma old_kept (S T : Sensors R L) (V : View Plane L) :
    (S.bose V).Embeds ((S ++ T).bose V) (old S T) := by
  rw [bose,View.maskBose,Bose.masks_embeds_iff (old_inj S T)]
  refine ⟨?_,fun i => ?_⟩
  · have eq : old S T ∘ Sum.inl = (Sum.inl : Empty → slot (S ++ T)) :=
      funext (fun e => e.elim)
    rw [eq]
    exact (Bose.empty R V).embeds_masks _ _
  · rw [Signal.rename_C]
    exact V.applied_maskBose (S ++ T).masks (S ++ T).z (.inl i)

end Sensors

namespace High
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams} {n : ℕ}
  {s : Scale q P} {V : View Plane L} {S : Sensors (𝓞 K) L}
  {z : Fin n → L → 𝓞 K} {ρ : ℝ} {v : FinPlace K}

def base (S : Sensors (𝓞 K) L) (V : View Plane L) (v : FinPlace K) :=
  (S.map v.toWhole).bose V

lemma converted (S T : Sensors (𝓞 K) L) (v : FinPlace K) :
    (S ++ T).map v.toWhole = (S.map v.toWhole ++ T.map v.toWhole) := by
  change Sensors.map (Sensors.append S T) _ =
    Sensors.append (S.map v.toWhole) (T.map v.toWhole)
  unfold Sensors.map Sensors.append
  congr 1
  funext i
  cases i <;> rfl

lemma old_embeds (shape₀ : Batch → Tent) (V : View Plane L) (S : Sensors (𝓞 K) L)
    (z : Fin n → L → 𝓞 K) (v : FinPlace K) (hist : Hist) :
    ∃ e, (base S V v).Embeds (base (install shape₀ z S hist) V v) e := by
  induction hist with
  | nil => exact ⟨_,.refl _⟩
  | cons b hist ih =>
    obtain ⟨_,h⟩ := ih
    unfold base
    rw [install,converted]
    exact ⟨_,h.trans (Sensors.old_kept ((install shape₀ z S hist).map v.toWhole)
      ((fresh shape₀ z b).map v.toWhole) V)⟩

end High
end Activation
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
