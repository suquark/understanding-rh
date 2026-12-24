module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Fractions.SpreadRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype J]

/-- The single insertion gives both distances to the endpoints and
the inequality between any pair, with the chosen real fraction. -/
theorem Rows.mix (A : Rows K I) (i : I → J) (a b : J → I)
    (ha : Function.LeftInverse a i) (hb : Function.LeftInverse b i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K J, Sharp B ∧ Keeps A i B ∧ B.sees (fun d =>
      (∀ x, Between d (i (a x)) (i (b x)) x t) ∧
      ∀ x y, d x y ≤ (1-t)*d (i (a x)) (i (a y)) + t*d (i (b x)) (i (b y))) := by
  obtain ⟨G,live,law,cap,settled,old,_,h⟩ :=
    geometry_real i a b ha hb t ht A.laws A.cap
  exact ⟨⟨G,live,law,cap⟩,sharp_of_settled settled,preserves_dist old,h.mono fun _ u => u.2⟩

end InsertRows
namespace InsertRows
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

theorem Rows.add (A : Rows K I) (a b : J → I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K (I ⊕ J), Sharp B ∧ Keeps A Sum.inl B ∧ B.sees (fun d =>
      (∀ j, Between d (.inl (a j)) (.inl (b j)) (.inr j) t) ∧
      ∀ j k, d (.inr j) (.inr k) ≤ (1-t)*d (.inl (a j)) (.inl (a k)) +
        t*d (.inl (b j)) (.inl (b k))) := by
  obtain ⟨B,h,r,m⟩ := A.mix Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  exact ⟨B,h,r,m.mono fun _ u => ⟨fun j => u.1 (.inr j),fun j k => u.2 (.inr j) (.inr k)⟩⟩

end InsertRows
