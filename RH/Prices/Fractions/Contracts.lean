module
public import RH.Prices.Fractions.ConvexRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

/-- A condition on the old distances which can be requested upon any
enlargement. We need conjunctions of affine comparisons only. -/
def Retained (K : Type) [Field K] (P : Distance I → Prop) :=
  ∀ {J : Type} {A : Rows K I} {B : Rows K J} {i : I → J},
    Keeps A i B → A.sees P → B.sees (fun e => P (e.pull i))

namespace Retained
variable {P Q : Distance I → Prop}

lemma both (h : Retained K P) (k : Retained K Q) :
    Retained K (fun d => P d ∧ Q d) :=
  fun t g => (h t (g.mono fun _ v => v.1)).and (k t (g.mono fun _ v => v.2))

lemma le (a b : Distance I → ℝ)
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    Retained K (fun d => a d ≤ b d) := fun k => k a b ha hb

lemma eq (a b : Distance I → ℝ)
    (ha : LinearTest a := by wire_linear) (hb : LinearTest b := by wire_linear) :
    Retained K (fun d => a d = b d) := fun k ok => k.eq a b ok ha hb

lemma part (a b c : I) (t : ℝ) :
    Retained K (fun d => Between d a b c t) := fun k => k.between

lemma all {T : Type} [Finite T] {H : T → Distance I → Prop}
    (p : ∀ x, Retained K (H x)) : Retained K (fun d => ∀ x, H x d) :=
  fun k h => eventually_all.mpr fun x => p x k (h.mono fun _ a => a x)

lemma top [Fintype I] (M : ℝ) : Retained K (fun d : Distance I => ∀ i j, d i j ≤ M) :=
  all fun i => all fun j => le (fun d => d i j) (fun _ => M)

lemma pull (h : Retained K P) (f : I → J) :
    Retained K (fun d : Distance J => P (d.pull f)) := by
  intro U A B i keep held
  let A' := A.read f 1 zero_le_one
  have old : A'.sees P := by apply Rows.read_iff.mpr; simp only [one_mul]; exact held
  have k : Keeps A' (i ∘ f) B := by
    intro a b ha hb le
    have original := Rows.read_iff.mp le
    simp only [one_mul] at original
    exact keep _ _ (ha.pull f) (hb.pull f) original
  exact h k old
end Retained

structure Contracts (d e : Distance I) (o : I) : Prop where
  down : ∀ i j, e i j ≤ d i j
  radii : ∀ i, e o i = d o i
  line : ∀ i j, d o i + d o j = d i j → e i j = d i j

lemma Contracts.segment {d e : Distance I} {o x y : I} {t : ℝ}
    (s : Contracts d e o) (m : IsPseudo d) (n : IsPseudo e)
    (h : Between d x y o t) : Between e x y o t := by
  have l := s.line x y (by rw [m.comm o x,h.1,h.2]; ring)
  rw [Between,n.comm x o,s.radii,s.radii,l,m.comm o x]
  exact h

abbrev leftEnd {I : Type} (i : I) : I ⊕ I := Sum.inl i
abbrev halfEnd {I : Type} (i : I) : I ⊕ I := Sum.inr i
def innerDist (d : Distance (I ⊕ I)) : Distance I :=
  fun i j => 2*d (halfEnd i) (halfEnd j)

structure Half (d : Distance (I ⊕ I)) (o : I) : Prop where
  mid : ∀ i, Between d (leftEnd o) (leftEnd i) (halfEnd i) (1/2)
  down : ∀ i j, innerDist d i j ≤ d (leftEnd i) (leftEnd j)

lemma Half.contracts {d : Distance (I ⊕ I)} {o : I}
    (h : Half d o) (r : IsPseudo d) : Contracts (d.pull leftEnd) (innerDist d) o := by
  have line (i j) (eq : d (leftEnd o) (leftEnd i) + d (leftEnd o) (leftEnd j) =
      d (leftEnd i) (leftEnd j)) : innerDist d i j = d (leftEnd i) (leftEnd j) := by
    apply le_antisymm (h.down i j)
    have v := r.triangle (leftEnd i) (halfEnd i) (leftEnd j)
    rw [r.comm (leftEnd i) (halfEnd i)] at v
    unfold innerDist
    linarith only [v,r.triangle (halfEnd i) (halfEnd j) (leftEnd j),
      (h.mid i).2,(h.mid j).2,eq]
  exact ⟨h.down,fun i => line o i (by rw [r.self,zero_add]),line⟩

theorem Rows.half [Fintype I] (A : Rows K I) (o : I) :
    ∃ B : Rows K (I ⊕ I), Keeps A leftEnd B ∧ B.sees (fun d => Half d o) := by
  have : Nonempty I := ⟨o⟩
  obtain ⟨B,_,ab,g⟩ := A.add (fun _ => o) (id : I → I) (t:=1/2) (by norm_num)
  refine ⟨B,ab,?_⟩
  filter_upwards [g,B.meaning] with p w r
  refine ⟨w.1,fun i j => ?_⟩
  have u := w.2 i j
  rw [r.self,mul_zero,zero_add] at u
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp (by simpa only [one_div,div_eq_inv_mul,mul_one,id_eq] using u)

end InsertRows
