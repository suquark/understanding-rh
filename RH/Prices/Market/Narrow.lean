module
public import RH.Prices.Height.Request
public import RH.Prices.Height.UniformBounds

@[expose] public section
/-!
The algebraic part of TensorHeight.Spool.first_table is unchanged.
A span at an arbitrary requested precision permits any positive grid length.
The same improvement removes the lower bound on the length of each
positive issued row in TensorHeight.Request.finish.
-/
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
    ∃ L : ℕ, 0 < L ∧ ∃ B : Alpha K S,
      (∀ m y, (m,y) ∈ B → ∃ j : ℤ, 0 ≤ j ∧ issue m (Obj.map f y) j ∈ P) ∧
      ∃ τ, Runs B L (r.obj^L) k (1/k) τ := by
  have hk : (0:ℝ) < k := by linarith only [hdim,bits_nonneg r.X]
  have hsmall : 1 / (k:ℝ) ≤ 1 := (div_le_iff₀ hk).mpr (by
    rw [one_mul]; linarith only [bits_nonneg r.X, hdim])
  have room : -2*(k:ℝ) + (1/(k:ℝ))/2 + k + 2 * bits r.X ≤ 0 := by
    linarith only [hsmall,hdim]
  have h8 : (8:ℝ) ≤ (1/k:ℝ) * ↑(8*k : ℕ) := by
    push_cast
    exact le_of_eq (by field_simp)
  have hp : 0 < k := by exact_mod_cast hk
  have bound : 1/(↑(2*k:ℕ):ℝ) ≤ 1/(k:ℝ)/2*J := by
    rw [Nat.cast_mul, Nat.cast_ofNat,show 1/(2*(k:ℝ)) = 1/(k:ℝ)/2 by field_simp]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hj)
  obtain ⟨A,sa,d,hd,τ,t⟩ := sold (k*J) (2*k) (Nat.mul_pos hp hj) (Nat.mul_pos (by decide) hp)
  rw [Nat.cast_mul,one_mul] at t
  have ok := t.weaken le_rfl bound
  let plus := t.finite.inter_of_left {q | 0 < q.1}
  let Z : Alpha K T := (fun j => (J*j.1,j.2)) '' (A ∩ {q | 0 < q.1})
  have zs : Z.Finite := plus.image _
  have rate : 0 < 8*k := by positivity
  have valid : ∀ j ∈ Z, ∃ hn : 0 < j.1, ∀ R : Raw K T, R.obj = j.2 →
      printable P (-2*(k:ℝ)) hn rate R := by
    rintro _ ⟨y,⟨m,h⟩,rfl⟩
    refine ⟨Nat.mul_pos hj h,fun R eq => pay y.1 h R ?_ rate⟩
    rw [eq]
    exact sa m
  choose R repr using (fun j : Z => j.val.2.exists_rep)
  choose pos send using (fun j : Z => valid j.val j.property)
  choose x u billed hits using (fun j : Z => send j (R j) (repr j))
  obtain ⟨D,cost,validRows,bill⟩ := stock rate zs pos R repr x u billed hits
  let B := available D
  refine ⟨J*d,Nat.mul_pos hj hd,B.pre f,?_,?_⟩
  · intro m y h
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
    exact selected.valid (fun z hz => (validRows t z hz).2) ht
  refine ⟨issueStart (J*d) cost (Fintype.card (LocalIndex K)) (8*k) τ,Runs.pull left ?_⟩
  rw [map_pow]
  refine Runs.issue bill (fun t z hz e => ((validRows t z hz).1.ne' e).elim) (r.map f) hk rate h8 (Nat.mul_pos hj hd) room ?_
  simpa only [Z,pad,Raw.map_obj,pow_mul] using
    (Runs.dilate (c:=(k:ℝ)) (b:=1/(k:ℝ)/2) hj ok.trim)

end

variable {c e : ℕ}
theorem finish [Finite S] [Nonempty S]
    (r : Raw K S) (V : Menu K S)
    (hc : 0 < c) (he : 0 < e)
    {J : ℕ} (hj : 0 < J) {B : Alpha K S}
    {τ : ℕ} (hit : Runs B J (r.obj^J) (needed r c e) (1/(needed r c e:ℝ)) τ)
    (sold : ∀ m y, (m,y) ∈ B → 0 < m → CertifiedSpan y ((V : Set (Obj K S))^m)) :
    AtPrecision V 1 r.obj c e := by
  have height : c ≤ needed r c e := by unfold needed level; omega
  have fee : 3*e ≤ needed r c e := by unfold needed level; omega
  have budget : 0 < 3*e := by positivity
  have first := hit.weaken (Nat.cast_le (α:=ℝ) |>.mpr height)
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr fee))
  refine Runs.change V.live hc he hj ?_ first
  intro m y hy hm u hu
  exact (sold m y hy hm).padded hm budget u hu

end ShortFit.Direct
end
