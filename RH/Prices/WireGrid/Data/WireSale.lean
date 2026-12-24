module
public import RH.Prices.Height.GradedSums
public import RH.Prices.WireGrid.Data.WireFees

/-! Each occurrence of a summand comes with the shared bits that locate
it in the sum. Quote this product once, independently of the power. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open scoped Classical
namespace WireTicket
variable {K S I J : Type} [Field K]

def shifted (f : S → I) (Q : Finset (Obj K S × ℚ)) : Finset (Obj K I × ℚ) :=
  Q.image fun z => (Obj.map f z.1,z.2)

variable [Fintype S] [Fintype J]
def entry (L : Layout S J) (a : J → K) (k : ℕ) :=
  (Raw.of L a).obj * (Raw.label K (id : S → S) Bool).obj ^ k

def quotes (L : Layout S J) (r u : ℚ) :
    GradedSum K J → ℕ → Finset (Obj K S × ℚ)
  | .atom a e,k => if a = 0 then ∅ else {(entry L a k,u-1-r*e)}
  | .join l t,k => quotes L r u l (k+1) ∪ quotes L r u t (k+1)

lemma live (L : Layout S J) (r u : ℚ) (w : GradedSum K J)
    (k : ℕ) (y) (mem : y ∈ quotes L r u w k) : y.1 ≠ 0 := by
  induction w generalizing k with
  | atom a e =>
    rw [quotes] at mem
    split at mem
    · simp at mem
    · next nz =>
      obtain rfl := Finset.mem_singleton.mp mem
      exact mul_ne_zero (fun h => nz (Raw.obj_zero.mp h)) (pow_ne_zero k (Raw.label_ne _ _ _))
  | join l t hl ht =>
    rw [quotes,Finset.mem_union] at mem
    exact mem.elim (hl _) (ht _)

variable [NumberField K] [TensorHeight.Rows K]

inductive Sale (Q : Finset (Obj K I × ℚ)) (r : ℚ) : Obj K I → ℚ → Prop where
  | table {S X : Type} [Fintype S] [Fintype X]
      {L : Layout S X} {z : X → K} (s : S → I) (u : ℚ)
      (hz : IntegralEntries z)
      (b : LocalIndex K → ℝ) (hb : tax b ≤ 0)
      (w : LocalIndex K → GradedSum K X) (sum : ∀ t, (w t).value = z)
      (ok : ∀ t, (w t).Fits t (b t))
      (columns : ∀ t, shifted s (quotes L r u (w t) 0) ⊆ Q) :
      Sale Q r (Obj.map s (Raw.of L z).obj) u

variable {Q B : Finset (Obj K I × ℚ)} {r u : ℚ} {X : Obj K I}

lemma Sale.mono (h : Sale Q r X u) (sub : Q ⊆ B) : Sale B r X u := by
  cases h with
  | table s u hz b hb w sum ok col =>
    exact .table s u hz b hb w sum ok (fun t => (col t).trans sub)

omit [Fintype J] in
lemma Sale.map (h : Sale Q r X u) (f : I → J) :
    Sale (shifted f Q) r (Obj.map f X) u := by
  cases h with
  | table s u hz b hb w sum ok col =>
    rw [Obj.map_map]
    refine .table (f ∘ s) u hz b hb w sum ok ?_
    intro t y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_,col t (Finset.mem_image_of_mem _ hz),by simp only [Obj.map_map]⟩

end WireTicket
end
