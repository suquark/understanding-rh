module
public import RH.Prices.Sampling.FitAnswers

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open Menu Tropical.Units
namespace Book
variable (r : Book K S)

/- Every extension of the submitted lists preserves the requested
comparisons, with integer slack 2. -/
lemma precision {d : ℝ} (hd : 0 < d) {n : ℕ} (e : ⌈2/d⌉₊ ≤ n) :
    2 ≤ ((n : ℝ)+1)*d :=
  (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans
    ((Nat.cast_le.mpr e).trans (le_add_of_nonneg_right zero_le_one)))

lemma covers (t : Finset (Menu K S)) : ∀ᶠ s : r.Packet in atTop, t ⊆ s.1.1 := by
  filter_upwards [eventually_ge_atTop (((t,∅),∅,0) : r.Packet)] with s h
  exact h.1.1

lemma multiplicative {u v : Obj K S} (hu : u ≠ 0) (hv : v ≠ 0) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ w in r.draft, |w (u*v) - (w u + w v)| ≤ d := by
  have hn := mul_ne_zero hu hv
  apply r.stages.mpr
  let x := single u hu
  let y := single v hv
  filter_upwards [r.covers {x,y,x*y},eventually_ge_atTop (((∅,∅),∅,⌈2/d⌉₊) : r.Packet)] with s inc g
  intro _ a h
  have le := h.mul x (inc (by simp)) y (inc (by simp)) (inc (by simp))
  have e := precision hd g.2.2
  rw [amount hn,amount hu,amount hv,single_mul hu hv,← add_div,← sub_div,abs_div,
      abs_of_pos (by positivity : 0 < (s.2.2:ℝ)+1),div_le_iff₀ (by positivity),mul_comm d]
  apply le_trans _ e
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact_mod_cast le.1
  · rw [sub_le_iff_le_add']
    exact_mod_cast le.2

lemma tx {u : Obj K S} (hu : u ≠ 0) {m : Menu K S} (h : Cert (single u hu) m)
    {d : ℝ} (hd : 0 < d) :
    ∀ᶠ w in r.draft, ∃ v ∈ m, w u ≤ w v + d := by
  let t := Certified.atoms m
  apply r.stages.mpr
  let x := single u hu
  let test : Test K S := ⟨(x,t),Certified.leaves h (Set.mem_singleton _) hu⟩
  filter_upwards [r.covers (insert x t),eventually_ge_atTop (((∅,∅),{test},⌈2/d⌉₊) : r.Packet)] with s sub g
  intro _ a r'
  have ac : r.ask s x t :=
    Finset.mem_image.mpr ⟨test,g.2.1 (Finset.mem_singleton_self _),rfl⟩
  have inc : t ⊆ s.1.1 := (Finset.subset_insert _ _).trans sub
  have e := precision hd g.2.2
  obtain ⟨j,hj,hv⟩ := r'.anywhere _ (sub (Finset.mem_insert_self ..)) t inc ac
  obtain ⟨v,vh,hn,rfl⟩ := Certified.mem_atoms.mp hj
  refine ⟨v,vh,?_⟩
  rw [amount hu,amount hn,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (by positivity),mul_comm d]
  apply le_trans _ e
  rw [sub_le_iff_le_add]
  exact_mod_cast hv.trans (by omega)

lemma nonnegative (x : Obj K S) : ∀ᶠ z in r.draft, 0 ≤ z x := by
  apply r.stages.mpr
  exact Eventually.of_forall fun s _ a _ => by dsimp [read]; split <;> positivity

lemma valid {G : Filter (Obj K S → ℝ)} (sub : G ≤ r.draft) :
    Sheet (closeRows G id) Prod.snd := by
  apply correct
  · apply Eventually.filter_mono sub
    apply r.stages.mpr
    exact Eventually.of_forall fun s _ a _ => by simp [read]
  · exact fun w => (r.nonnegative w).filter_mono sub
  · exact fun hu hv _ d => (r.multiplicative hu hv d).filter_mono sub
  · exact fun hu e _ d => (r.tx hu e d).filter_mono sub

variable {x : Obj K S} (hx : x ≠ 0)
lemma upper {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in r.draft, z x ≤ r.fee (single x hx) + d := by
  let y := single x hx
  apply r.stages.mpr
  filter_upwards [eventually_ge_atTop ((({y},∅),∅,⌈2/d⌉₊) : r.Packet)] with s g
  intro b a h
  have m := g.1.1 (Finset.mem_singleton_self y)
  have le := (Nat.cast_le.mpr (h.cap _ m)).trans (b.top _ m)
  rw [amount hx,div_le_iff₀ (by positivity),mul_comm (_ + d),mul_add]
  exact le.trans (add_le_add_right (precision hd g.2.2) _)

lemma lower (m : r.mark (single x hx)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ z in r.draft, r.minimum (single x hx) ≤ z x + d := by
  let y := single x hx
  apply r.stages.mpr
  filter_upwards [eventually_ge_atTop ((({y},{(⟨y,m⟩ : {i // r.mark i})}),∅,⌈2/d⌉₊) : r.Packet)] with s g
  intro b a h
  have le := b.base _ (g.1.2 (Finset.mem_singleton_self (⟨y,m⟩ : {i // r.mark i})))
  have low := h.low _ (g.1.1 (Finset.mem_singleton_self y))
  rw [amount hx,← sub_le_iff_le_add,le_div_iff₀ (by positivity),mul_comm (_ - d),mul_sub,
    sub_le_iff_le_add]
  exact le.trans (add_le_add (Nat.cast_le.mpr low) (precision hd g.2.2))

end Book
end ShortFit
end
