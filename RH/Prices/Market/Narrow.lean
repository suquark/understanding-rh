module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Request

@[expose] public section
/-! A comparison at the requested precision allows any positive grid
length. Each positive issued letter then uses its own power test. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical Pointwise
noncomputable section
namespace ShortFit.Direct
open TensorHeight.Spool TensorHeight.Request Filter
variable {K S T : Type} [Field K]
variable {J : ℕ} {U : Menu K T} {f : S → T}

section
variable [NumberField K] [Rows K]

theorem first_table [Fintype T] [Nonempty T] {g : T → S} {k : ℕ}
    (r : Raw K S) (left : Function.LeftInverse g f)
    (hj : 0 < J) (hdim : 1 + 2 * bits r.X ≤ (k:ℝ))
    (sold : CertifiedSpan ((Obj.map f r.obj)^J) (U : Set (Obj K T)))
    {P : Submonoid (GradedTensor K T)}
    (pay : ∀ l (hl : 0 < l) (R : Raw K T), (l,R.obj) ∈ Packets (U : Set _) →
      ∀ hk : 0 < 8*k, printable P (-2*(k:ℝ)) (Nat.mul_pos hj hl) hk R) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ m y, (m,y) ∈ B → ∃ j : ℤ, 0 ≤ j ∧ issue m (Obj.map f y) j ∈ P) ∧
      ∃ τ : ℕ, ∀ m ≥ τ, DualBound (Words B (J*m)) (↑k*(J*m:ℕ))
        (1/(k:ℝ)*(J*m:ℕ)) (r.obj^(J*m)) := by
  have hk : (0:ℝ) < k := by linarith only [hdim,bits_nonneg r.X]
  have hsmall : 1 / (k:ℝ) ≤ 1 := (div_le_iff₀ hk).mpr (by
    rw [one_mul]; linarith only [bits_nonneg r.X, hdim])
  have room : -2*(k:ℝ) + (1/(k:ℝ))/2 + k + 2 * bits r.X ≤ 0 := by
    linarith only [hsmall,hdim]
  have h8 : (8:ℝ) ≤ (1/k:ℝ) * ↑(8*k : ℕ) := by
    push_cast
    exact le_of_eq (by field_simp)
  have hp : 0 < k := by exact_mod_cast hk
  obtain ⟨A,fa,sa,τ,t⟩ := sold.cheap ((k:ℝ)*J) (1/(k:ℝ)/2*J) (by positivity) (by positivity)
  let Z := pad J A
  have zs : Z.Finite := fa.image _
  have rate : 0 < 8*k := by positivity
  have valid : ∀ j ∈ Z, ∃ hn : 0 < j.1, ∀ R : Raw K T, R.obj = j.2 →
      printable P (-2*(k:ℝ)) hn rate R := by
    rintro _ ⟨y,m,rfl⟩
    have h : 0 < y.1 := (sa m).1
    refine ⟨Nat.mul_pos hj h,fun R eq => pay y.1 h R ?_ rate⟩
    rw [eq]
    exact Ready.packets (sa m)
  choose R repr using (fun j : Z => j.val.2.exists_rep)
  choose pos send using (fun j : Z => valid j.val j.property)
  choose x u billed hits using (fun j : Z => send j (R j) (repr j))
  obtain ⟨D,cost,validRows,bill⟩ := stock rate zs pos R repr x u billed hits
  let B := available D
  have fb : B.Finite := by
    refine Set.finite_iUnion fun i => ?_
    have fs : (blocks (D i)).Finite := Blocks.library_finite ..
    exact fs.image _
  refine ⟨B.pre f,Alpha.finite_pre fb left,?_,?_⟩
  · intro m y h
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
    exact selected.valid (fun z hz => (validRows t z hz).2) ht
  let threshold := minimumLength cost (Fintype.card (LocalIndex K)) (8*k)
  refine ⟨max τ threshold,?_⟩
  intro m late
  obtain ⟨hm,hm'⟩ := max_le_iff.mp late
  have hcost : threshold ≤ J*m := hm'.trans (Nat.le_mul_of_pos_left _ hj)
  have p := (t m hm).mono (words_pad hj) le_rfl le_rfl
  rw [←pow_mul,mul_assoc (k:ℝ),mul_assoc (1/(k:ℝ)/2),←Nat.cast_mul] at p
  have done := bill.redeem (fun t z hz e => ((validRows t z hz).1.ne' e).elim) (r.map f)
    hk rate h8 room _ hcost p
  rw [Raw.map_obj,←map_pow] at done
  exact done.word_unmap left

end

variable {c e : ℕ}
theorem finish [Finite S] (r : Raw K S) (V : Menu K S) (he : 0 < e)
    {J : ℕ} (hj : 0 < J) {B : Alpha K S} (fin : B.Finite) {τ : ℕ}
    (hit : ∀ m ≥ τ, DualBound (Words B (J*m)) (↑(needed r c e)*(J*m:ℕ))
      (1/(needed r c e:ℝ)*(J*m:ℕ)) (r.obj^(J*m)))
    (sold : ∀ m y, (m,y) ∈ B → 0 < m → CertifiedSpan y ((V : Set (Obj K S))^m)) :
    BlockTests r.obj V c e := by
  have height : c ≤ needed r c e := by unfold needed level; omega
  have fee : 2*e ≤ needed r c e := by unfold needed level; omega
  apply BlockTests.combine (τ:=τ) he hj fin sold
  intro m hm
  exact (hit m hm).mono Set.Subset.rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr height) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr fee)) (Nat.cast_nonneg _))

end ShortFit.Direct
end
