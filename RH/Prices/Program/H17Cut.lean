module
public import RH.Prices.Program.H17Push

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {A : Type} [Finite A]

def above (v : FinPlace K) (q : ℤ) (T U : A → K) :=
  ∀ i, v.reading (T i - U i) ≤ WithZero.exp (q-1)

def clears (v : FinPlace K) (L : Layout S A) (T : A → K)
    (G : Filter (Money K)) (r : Cost K) :=
  ∃ C : Finset (A → K), ∀ᶠ p in G, ∀ q : ℤ, ∃ U ∈ C, above v q T U ∧
    (U ≠ 0 → height (Raw.of L U).obj p + q * log v.step ≤ r p)

namespace LeafCut

variable {I : Type} [Finite I] (v : FinPlace K) (L : Layout S I)

/-- Only the nonzero summands provide norm thresholds. -/
def levels : Tree (I → K) → Finset ℤ
  | .leaf X => if X = 0 then ∅ else {topOrder v (Raw.of L X).obj}
  | .join l r => levels l ∪ levels r

def takeAt (q : ℤ) : Tree (I → K) → I → K
  | .leaf X => if q ≤ topOrder v (Raw.of L X).obj then X else 0
  | .join l r => takeAt q l + takeAt q r

def menu (a : Tree (I → K)) : Finset (I → K) :=
    insert 0 ((levels v L a).image (fun q => takeAt v L q a))

theorem same (a : Tree (I → K)) (q j : ℤ)
    (h : ∀ k ∈ levels v L a, (q ≤ k ↔ j ≤ k)) :
    takeAt v L q a = takeAt v L j a := by
  induction a with
  | leaf X =>
    by_cases hx : X = 0
    · simp [takeAt,hx]
    · simp only [takeAt,h _ (show topOrder v (Raw.of L X).obj ∈
        levels v L (.leaf X) by simp [levels,hx])]
  | join l r hl hr =>
    simp only [takeAt]
    rw [hl (fun k hk => h k (Finset.mem_union_left _ hk)),
      hr (fun k hk => h k (Finset.mem_union_right _ hk))]

theorem empty (a : Tree (I → K)) (q : ℤ)
    (h : ∀ k ∈ levels v L a, ¬ q ≤ k) : takeAt v L q a = 0 := by
  induction a with
  | leaf X =>
    by_cases hx : X = 0
    · simp [takeAt,hx]
    · exact ite_eq_right (h _ (by simp [levels,hx]))
  | join l r hl hr =>
    simp only [takeAt,hl (fun k hk => h k (Finset.mem_union_left _ hk)),
      hr (fun k hk => h k (Finset.mem_union_right _ hk)),zero_add]

/-- Round the requested order up to the first retained level.
If no nonzero summand remains, the cut is zero. -/
lemma round (a : Tree (I → K)) (q : ℤ) :
    takeAt v L q a = 0 ∨ ∃ j ∈ levels v L a, q ≤ j ∧ takeAt v L q a = takeAt v L j a := by
  let s := (levels v L a).filter (q ≤ ·)
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hj : j ∈ s := Finset.min'_mem s hs
    obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
    have sameQ : takeAt v L q a = takeAt v L j a :=
      same v L a q j fun k hk =>
        ⟨fun hq => Finset.min'_le s k (Finset.mem_filter.mpr ⟨hk,hq⟩),fun hj => hj2.trans hj⟩
    exact Or.inr ⟨j,hj1,hj2,sameQ⟩
  exact Or.inl (empty v L a q (fun k hk hq => hs ⟨k,Finset.mem_filter.mpr ⟨hk,hq⟩⟩))

theorem err (a : Tree (I → K)) (q : ℤ) : above v q (value a) (takeAt v L q a) := by
  induction a with
  | leaf X =>
    intro i
    simp only [value,takeAt]
    split
    · simp
    · next lt =>
      by_cases nz : X = 0
      · simp [nz]
      simp only [Pi.zero_apply,sub_zero]
      exact (reading_le v L nz i).trans (WithZero.exp_le_exp.mpr (by omega))
  | join l r hl hr =>
    intro i
    simp only [value,takeAt,Pi.add_apply]
    rw [show value l i + value r i - (takeAt v L q l i + takeAt v L q r i) =
      (value l i - takeAt v L q l i) + (value r i - takeAt v L q r i) by ring]
    exact (v.reading.map_add _ _).trans (max_le (hl i) (hr i))

variable {G : Filter (Money K)} {Z : Kit K}

omit [NumberField K] in
lemma addCost (base : G ≤ paper Z) (Y U : I → K) :
    ∀ᶠ p in G, Y+U ≠ 0 →
       (Y ≠ 0 ∧ height (Raw.of L (Y+U)).obj p ≤ height (Raw.of L Y).obj p + price S p) ∨
       (U ≠ 0 ∧ height (Raw.of L (Y+U)).obj p ≤ height (Raw.of L U).obj p + price S p) := by
  by_cases nz : Y+U ≠ 0
  · let Q (i : Bool) := if i then U else Y
    have eq : ∑ i, Q i = Y+U := by simp [Q,add_comm]
    have sub : (L.map Subtype.val).supp ⊆ S := by
      rw [Layout.supp_map]
      rintro _ ⟨j,_,rfl⟩
      exact j.property
    filter_upwards [(Width.binary Z _ sub Q (eq ▸ nz)).filter_mono base] with p ⟨j,n,b⟩
    intro _
    rw [eq] at b
    have le := mul_le_mul_of_nonneg_right b HeightCount.log_pos.le
    rw [add_mul] at le
    cases j
    · exact Or.inl ⟨n,le⟩
    · exact Or.inr ⟨n,le⟩
  exact Eventually.of_forall fun _ a => (nz a).elim

/-- Both children are tested at the same order. -/
lemma bound (base : G ≤ paper Z) (a : Tree (I → K)) (q : ℤ) :
    ∀ᶠ p in G, ∀ b, paid v L p b a → takeAt v L q a ≠ 0 →
      height (Raw.of L (takeAt v L q a)).obj p + q * log v.step ≤ b := by
  induction a with
  | leaf X =>
    refine Eventually.of_forall ?_
    intro p b ok
    simp only [takeAt,paid] at *
    split
    · next cond =>
      intro nz
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Int.cast_le.mpr cond)
        (log_nonneg v.one_lt_step.le)) _) (ok nz)
    · exact fun nz => (nz rfl).elim
  | join l r hl hr =>
    filter_upwards [hl,hr,addCost L base (takeAt v L q l) (takeAt v L q r)] with p h k f
    intro b pay
    rw [takeAt]
    intro nz
    obtain ⟨n,g⟩|⟨n,g⟩ := f nz
    · linarith only [h _ pay.1 n,g]
    · linarith only [k _ pay.2 n,g]

/-- There is at most one candidate per distinct nonzero norm, plus zero.
Only the additions at those finitely many orders need price tests. -/
theorem cuts (base : G ≤ paper Z) (a : Tree (I → K)) :
    (menu v L a).card ≤ (levels v L a).card + 1 ∧
    ∀ᶠ p in G, ∀ b, paid v L p b a → ∀ q : ℤ,
      takeAt v L q a ∈ menu v L a ∧
      (takeAt v L q a ≠ 0 → height (Raw.of L (takeAt v L q a)).obj p + q * log v.step ≤ b) := by
  refine ⟨(Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le _),?_⟩
  filter_upwards [(eventually_all_finset (levels v L a)).mpr (fun j _ => bound v L base a j)]
    with p h b paid q
  rcases round v L a q with zero|⟨j,hj,le,eq⟩
  · rw [zero]
    exact ⟨Finset.mem_insert_self ..,fun nz => (nz rfl).elim⟩
  rw [eq]
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj),fun nz => ?_⟩
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Int.cast_le.mpr le)
    (log_nonneg v.one_lt_step.le)) _) (h j hj b paid nz)

/-- Take the union over the preselected trees. For each price row the
same exact tree supplies a cut at every integer order. -/
theorem offer (base : G ≤ paper Z) {X : I → K} {r : Cost K} (h : Family v L X G r) :
    clears v L X G r := by
  obtain ⟨d,ok⟩ := h
  refine ⟨d.biUnion (menu v L),?_⟩
  filter_upwards [ok,(eventually_all_finset d).mpr (fun a _ => (cuts v L base a).2)] with p h good q
  obtain ⟨a,ha,rfl,pay⟩ := h
  obtain ⟨mem,fee⟩ := good a ha _ pay q
  exact ⟨_,Finset.mem_biUnion.mpr ⟨a,ha,mem⟩,err v L a q,fee⟩

end LeafCut
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
