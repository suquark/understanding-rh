module
public import RH.Prices.Fractions.Contracts

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

lemma onList {d : Distance I} (h : IsPseudo d) (i : J → I) : IsPseudo (d.pull i) :=
  ⟨fun x => h.self (i x),fun x y => h.comm (i x) (i y),fun x y z => h.triangle (i x) (i y) (i z)⟩

variable [Fintype I] {o : I} {P : Distance I → Prop}

omit [Fintype I] in
lemma halfBound {d : Distance (I ⊕ I)} {M : ℝ} (m : IsPseudo d) (h : Half d o)
    (cap : ∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) :
    ∀ i j, d i j ≤ 2*M := by
  have h0 : 0 ≤ M := (Rows.dNonneg m _ _).trans (cap o o)
  have radius (i : I ⊕ I) : d (leftEnd o) i ≤ M := by
    cases i with
    | inl j => exact cap o j
    | inr j => rw [(h.mid j).1]; linarith only [cap o j,h0]
  intro i j
  have k := m.triangle i (leftEnd o) j
  rw [m.comm i (leftEnd o)] at k
  linarith only [k,radius i,radius j]

lemma keepHalf (K : Type) [Field K] (o : I) :
    Retained K (fun d => Half d o) := by
  intro J A B i k h
  have a := (Retained.all (fun l : I => Retained.part (leftEnd o) (leftEnd l)
       (halfEnd l) (1/2))) k (h.mono fun _ v => v.mid)
  have b := (Retained.all fun l : I => Retained.all fun r : I =>
       Retained.le (fun d => 2*d (halfEnd l) (halfEnd r))
         (fun d => d (leftEnd l) (leftEnd r))) k (h.mono fun _ v => v.down)
  filter_upwards [a,b] with _ u v
  exact ⟨u,v⟩

/-- Each unsuccessful halving subtracts a fixed amount from the sum
of the two normalized chord lengths. -/
theorem nearHalf (o x y z : I) (can : Retained K P)
    (law : ∀ ⦃d e⦄, IsPseudo d → IsPseudo e → Contracts d e o → P d → P e)
    (M δ : ℝ) (n : ℕ) (R : ℝ) (small : R < n * δ)
    (A : Rows K I) (ok : A.sees P) (cap : A.sees (fun d => ∀ i j, d i j ≤ M))
    (cost : A.sees (fun d => d x z + d y z ≤ R)) :
    ∃ B : Rows K (I ⊕ I), B.sees (fun d => P (d.pull leftEnd) ∧ Half d o ∧
      (∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) ∧
      d (leftEnd x) (leftEnd z) + d (leftEnd y) (leftEnd z) ≤
        innerDist d x z + innerDist d y z + δ) := by
  induction n generalizing R A with
  | zero =>
    obtain ⟨_,a,b⟩ := (cost.and A.meaning).exists
    simp only [Nat.cast_zero,zero_mul] at small
    exact False.elim ((not_le.mpr small) ((add_nonneg (Rows.dNonneg b x z)
      (Rows.dNonneg b y z)).trans a))
  | succ n ih =>
    obtain ⟨B,k,h⟩ := A.half o
    have good := can k ok
    have top := (Retained.top M) k cap
    have r := k.le (fun d => d x z+d y z) (fun _ => R) cost
    let fits (d : Distance (I ⊕ I)) :=
      d (leftEnd x) (leftEnd z) + d (leftEnd y) (leftEnd z) ≤
        innerDist d x z + innerDist d y z + δ
    by_cases win : ∃ᶠ p in B.rows, fits (distTable p)
    · exact ⟨B.refine (P:=fits) win,(Rows.more (P:=fits) win good).and
        ((Rows.more (P:=fits) win h).and
        ((Rows.more (P:=fits) win top).and (Rows.here (P:=fits) win)))⟩
    have lose := not_frequently.mp win
    let C := B.read halfEnd 2 (by norm_num)
    apply ih (R-δ) (by push_cast at small; linarith only [small]) C
    · apply Rows.read_iff.mpr
      filter_upwards [h,B.meaning,Rows.read_iff.mp C.meaning,good] with p a b c g
      exact law (onList b leftEnd) c (a.contracts b) g
    · apply Rows.read_iff.mpr
      filter_upwards [h,top] with p a b
      exact fun i j => (a.down i j).trans (b i j)
    · apply Rows.read_iff.mpr
      filter_upwards [lose,r] with p a b
      unfold fits innerDist at a
      unfold Distance.pull at b
      linarith only [a,b]


/-- On any finite list of tests, the two prescribed chords can be made
exactly twice as long as the corresponding chords of the half triangle. -/
theorem stabilize (A : Rows K I) (o x y z : I) (can : Retained K P)
    (law : ∀ ⦃d e⦄, IsPseudo d → IsPseudo e → Contracts d e o → P d → P e)
    (ok : A.sees P) {M : ℝ} (cap : A.sees (fun d => ∀ i j, d i j ≤ M)) :
    ∃ B : Rows K (I ⊕ I), Sharp B ∧ B.sees (fun d => P (d.pull leftEnd) ∧ Half d o ∧
      (∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) ∧
      d (leftEnd x) (leftEnd z) = innerDist d x z ∧
      d (leftEnd y) (leftEnd z) = innerDist d y z) := by
  let v (j : ℕ) := 1/((j:ℝ)+1)
  let a (d : Distance (I ⊕ I)) := d (leftEnd x) (leftEnd z) + d (leftEnd y) (leftEnd z)
  let b (d : Distance (I ⊕ I)) := innerDist d x z + innerDist d y z
  have step (j : ℕ) : ∃ B : Rows K (I ⊕ I), B.sees (fun d =>
      P (d.pull leftEnd) ∧ Half d o ∧ (∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) ∧
        a d ≤ b d + v j) := by
    obtain ⟨n,k⟩ := exists_nat_gt (2*M/v j)
    exact nearHalf o x y z can law M (v j) n (2*M)
      ((div_lt_iff₀ (by unfold v; positivity)).mp k) A ok cap
      (cap.mono fun _ t => by linarith only [t x z,t y z])
  choose g hg using step
  have : Nonempty I := ⟨o⟩
  obtain ⟨C,ac⟩ := collect (s:=atTop) g (b:=2*M) (Eventually.of_forall fun j => by
    filter_upwards [(g j).meaning,hg j] with p m h
    exact halfBound m h.2.1 h.2.2.1)
  obtain ⟨B,s,k,r⟩ := C.corrected
  have last := r a b (by unfold a; wire_linear) (by unfold b innerDist; wire_linear) (by
    intro ε he
    apply (ac _).mpr
    filter_upwards [smallerThan he] with j hv
    exact (hg j).mono fun _ t => t.2.2.2.trans (add_le_add_right hv _))
  have star : C.sees (fun d => P (d.pull leftEnd) ∧ Half d o ∧
      ∀ i j : I, d (leftEnd i) (leftEnd j) ≤ M) := (ac _).mpr
    (Eventually.of_forall fun j => (hg j).mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have u := (Retained.both (Retained.pull can leftEnd) (Retained.both (keepHalf K o)
    (Retained.pull (Retained.top M) leftEnd))) k star
  refine ⟨B,s,?_⟩
  filter_upwards [u,last] with p h low
  have w : Half (distTable p) o := h.2.1
  refine ⟨h.1,w,h.2.2,?_,?_⟩ <;> unfold a b at low <;>
    linarith only [w.down x z,w.down y z,low]

end InsertRows
