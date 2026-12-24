module
public import RH.Coefficients.Phase.NetSeed
import Mathlib.Data.Finset.Union
public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Receipt
open scoped Classical
variable {R L X : Type} [CommRing R] {T : Bose R L X} {p n : ℕ}
    {x : Signal R L X} {f : PL} {S S' : Finset (Seed T p)}

abbrev With (S : Finset (Seed T p)) := Derivation T p (fun s => s ∈ S)

lemma weaken (h : With S n x f) (le : S ⊆ S') : With S' n x f := by
  induction h with
  | read h => exact .read h
  | two s hs => exact .two s (le hs)
  | add _ _ u v => exact .add u v
  | sup _ _ u v => exact .sup u v
  | mono _ h u => exact .mono u h
  | smul _ r u => exact .smul u r
  | mul_profile _ h g u => exact .mul_profile u h g
  | joint _ _ wx zy cap split u v => exact .joint u v wx zy cap split

lemma collect (h : Tag T p n x f) : ∃ S : Finset (Seed T p), With S n x f := by
  unfold Tag at h
  induction h with
  | read h => exact ⟨∅,.read h⟩
  | two s _ => exact ⟨{s},.two s (Finset.mem_singleton_self _)⟩
  | add _ _ l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    exact ⟨s∪t,.add (weaken a Finset.subset_union_left) (weaken b Finset.subset_union_right)⟩
  | sup _ _ l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    exact ⟨s∪t,.sup (weaken a Finset.subset_union_left) (weaken b Finset.subset_union_right)⟩
  | mono _ h l =>
    obtain ⟨s,a⟩ := l
    exact ⟨_,.mono a h⟩
  | smul _ r l =>
    obtain ⟨s,a⟩ := l
    exact ⟨_,.smul a r⟩
  | mul_profile _ h g l =>
    obtain ⟨s,a⟩ := l
    exact ⟨_,.mul_profile a h g⟩
  | joint _ _ wx zy cap split l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    exact ⟨s∪t,.joint (weaken a Finset.subset_union_left)
       (weaken b Finset.subset_union_right) wx zy cap split⟩

lemma collectAll {ι : Type} [Finite ι] {n : ι → ℕ} {x : ι → Signal R L X}
    {f : ι → PL} (h : ∀ i, Tag T p (n i) (x i) (f i)) :
    ∃ S : Finset (Seed T p), ∀ i, With S (n i) (x i) (f i) := by
  let _ := Fintype.ofFinite ι
  choose sets ok using fun i => collect (h i)
  exact ⟨Finset.univ.biUnion sets, fun i => weaken (ok i) fun s hs =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hs⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net.Receipt
end
