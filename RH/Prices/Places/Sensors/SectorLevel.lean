module
public import RH.Prices.Places.Columns.OffsetWords
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Enumerate tests without any support or finiteness oracle. The
outer list is ordered by length. For each length, vary the row degrees
and then the tap degrees in the supplied coordinate order. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Graded DigitLabels Filter

namespace SectorSchema.Scan

variable {X I : Type} [DecidableEq X] [DecidableEq I]
    (x : List X) (i : List I) (hx : ∀ a, a ∈ x) (hi : ∀ b, b ∈ i)

def box (x : List X) (hx : ∀ a, a ∈ x) (B : ℕ) : List (X →₀ ℕ) :=
  let a : Labels X := ⟨x,hx,inferInstance⟩
  bounded a (encode a (fun _ => B))

def level (B : ℕ) : List (Σ _ : ℕ, Deg X I) :=
  (List.range B).flatMap fun k =>
    ((box x hx B).product (box i hi B)).map (Sigma.mk (k+1))

def cut (t : Σ _ : ℕ, Deg X I) : ℕ :=
  max t.1 (max (x.toFinset.sup (fun a => t.2.1 a)) (i.toFinset.sup (fun b => t.2.2 b)))

theorem in_box (x : List X) (hx : ∀ a, a ∈ x) (f : X →₀ ℕ) {B : ℕ}
    (bound : x.toFinset.sup (fun a => f a) ≤ B) : f ∈ box x hx B := by
  apply bounded_covers
  intro a
  exact (Finset.le_sup (f:=fun a => f a) (List.mem_toFinset.mpr (hx a))).trans bound

theorem arrived (t : Σ _ : ℕ, Deg X I) (pos : 0 < t.1) {B : ℕ}
    (h : cut x i t ≤ B) : t ∈ level x i hx hi B := by
  rcases t with ⟨_|n,d⟩
  · exact (Nat.lt_irrefl 0 pos).elim
  rcases max_le_iff.mp h with ⟨hn,hb⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hb
  exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (Nat.lt_of_succ_le hn),
    List.mem_map.mpr ⟨d,List.mem_product.mpr ⟨in_box x hx _ h1,in_box i hi _ h2⟩,rfl⟩⟩

theorem visit (t : Σ _ : ℕ, Deg X I) (pos : 0 < t.1) :
    ∀ᶠ B in atTop, t ∈ level x i hx hi B :=
  (eventually_ge_atTop (cut x i t)).mono fun _ h => arrived x i hx hi t pos h

end SectorSchema.Scan
end
