module
public import RH.Tensor.Wires.Powers

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical Pointwise

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K S : Type} [Field K] {x : Obj K S} {V : Set (Obj K S)}

/-- The same finite test is used for valuation and for producing a restriction.
The output format is fixed by the target, before searching for a length. -/
lemma shared_sum [Fintype S] [Nonempty S] (nf : ¬ NumberField K) (r : Raw K S)
    (D : ℕ) (a : Obj K S) (h : CertifiedSpan (r.obj^D) {a}) :
    ∃ n : ℕ, 0 < n ∧ (a^n * coin K S^n).Res (r.obj^(D*n)) := by
  obtain ⟨A,ha,J,hJ,τ,run⟩ := h 1 1 one_pos one_pos
  -- At exponent zero we would not obtain a useful restriction.
  let n := J * (τ+1)
  have pos : 0 < n := Nat.mul_pos hJ (Nat.succ_pos _)
  have block := run.sound (τ+1) (Nat.le_succ _)
  simp only [one_mul,Nat.cast_one,div_one,← pow_mul,Nat.mul_assoc] at block
  let t := r.power (D*n)
  let := Fintype.ofFinite t.X
  obtain ⟨W,count,terms,tests⟩ := block _ t.lay t.val (r.power_obj _)
  obtain ⟨c,sum⟩ := PowerComparison.span (fun i : W => i.val) t.val (by
    intro g hg
    exact tests g (fun _ i => (nf (NumberField.of_ringEquiv ℚ K i)).elim) fun w hw => hg ⟨w,hw⟩)
  have size : Fintype.card W ≤ Fintype.card (Fin n → Fin 2) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [← Nat.cast_le (α:=ℝ),Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [one_mul,Real.rpow_natCast] using count
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨src,src_eq⟩ := (a^n).exists_rep
  have take (i : W) : src.lay.Res src.val t.lay (c i • i.val) := by
    obtain ⟨z,hz,rel⟩ := goods_of_word (words_mono ha (terms _ i.property))
    rw [Set.singleton_pow,Set.mem_singleton_iff] at hz
    have h : src.obj.Res (Raw.of t.lay (c i • i.val)).obj := by
      rw [src_eq,← hz]
      exact rel.trans (res_scalar _ _ _)
    exact Obj.res_obj.mp h
  have pick := Layout.res_sum_shared e take
  rw [sum] at pick
  refine ⟨n,pos,?_⟩
  rw [← src_eq,coin,Raw.label_pow,← Raw.prod_obj,←r.power_obj,Obj.res_obj]
  exact pick

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
