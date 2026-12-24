import RH.Digits.Splitting.BinaryInitialStage
import Mathlib.Data.Finset.Insert

/-! Adjoining an independent list of columns is equivalent to adjoining
the columns in sequence. Each step sees all the preceding records. The
old assignment can be pulled back along any map into its original table. -/
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open PriceDescent.Window Filter Certified Certified.Watch
open scoped Classical
namespace UniformDigits.BinaryInitial

variable {Ω : Type*} {G : Filter Ω} {k I : Type} [Field k]

def Extends (p : Ω → Obj k Plane → ℝ) (J : Ice G (ZMod 2))
    (V : View Plane I) {D : Type} [Finite D] (R : View Plane (I × D)) (δ : ℝ) : Prop :=
  ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} (π : L → I)
    {V' W' : View Plane L} {b : L → Fin n → ZMod 2} {z f e : ℝ},
    V.comap π ≤ V' → Paid p J V' W' b z f e →
    Paid p J (V'.comap Prod.fst ⊔ R.comap (fun i : L × D => (π i.1,i.2)))
      (W'.comap Prod.fst ⊔ R.comap (fun i : L × D => (π i.1,i.2)))
      (b ∘ Prod.fst) z f (e+δ)

variable {p : Ω → Obj k Plane → ℝ} {J : Ice G (ZMod 2)} {V W : View Plane I}
  {n : ℕ} {b : I → Fin n → ZMod 2} {z f e δ : ℝ}

section
variable {D : Type} [Finite D] {R : View Plane (I × D)}

theorem Extends.apply [Finite I] [Nonempty I] (h : Extends p J V R δ)
    (paid : Paid p J V W b z f e) :
    Paid p J (V.comap Prod.fst ⊔ R) (W.comap Prod.fst ⊔ R) (b ∘ Prod.fst) z f (e+δ) :=
  h id le_rfl paid

end

variable {A : Type} [Fintype A] {D : A → Type} [∀ a, Finite (D a)] [∀ a, Nonempty (D a)]
private abbrev Picks (D : A → Type) (s : Finset A) := ∀ i ∈ s, D i

private def takeRows (R : ∀ a, View Plane (I × D a)) (s : Finset A) :
    View Plane (I × Picks D s) :=
  View.join fun a : s => (R a).comap (fun i => (i.1,i.2 a a.property))

private def cut {L : Type} {s : Finset A} {a : A} (ha : a ∉ s) :
    (L × Picks D (insert a s)) ≃ ((L × Picks D s) × D a) :=
  (Equiv.prodCongr (Equiv.refl L)
    ((Finset.insertPiProdEquiv D ha).trans (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc ..).symm

omit [∀ a, Finite (D a)] [∀ a, Nonempty (D a)] in
private lemma take_insert {L : Type} {s : Finset A} {a : A} (ha : a ∉ s)
    (U : View Plane L) (π : L → I) (R : ∀ a, View Plane (I × D a)) :
    (((U.comap Prod.fst ⊔ (takeRows R s).comap (fun i : L × Picks D s => (π i.1, i.2))).comap
        Prod.fst ⊔ (R a).comap (fun i => (π i.1.1,i.2))).comap (cut ha)) =
    U.comap Prod.fst ⊔ (takeRows R (insert a s)).comap (fun i => (π i.1,i.2)) := by
  apply View.ext
  intro p i j
  constructor
  · rintro ⟨⟨l,h⟩,r⟩
    refine ⟨l,?_⟩
    rintro ⟨k,hk⟩
    rcases Finset.mem_insert.mp hk with rfl|k'
    · exact r
    exact h ⟨_,k'⟩
  · rintro ⟨l,h⟩
    exact ⟨⟨l, fun k => h ⟨k.val,Finset.mem_insert_of_mem k.property⟩⟩,h ⟨_,Finset.mem_insert_self ..⟩⟩

private lemma family (rows : Direct.Table (G.map p))
    (R : ∀ a, View Plane (I × D a)) (δ : A → ℝ)
    (h : ∀ a, Extends p J V (R a) (δ a)) (s : Finset A) :
    Extends p J V (takeRows R s) (∑ a ∈ s, δ a) := by
  induction s using Finset.induction_on with
  | empty =>
    intro L _ _ n π V' W' b z f e hv paid
    let g : (L × Picks D ∅) ≃ L := ⟨Prod.fst,fun i => (i,fun _ h => False.elim
      (Finset.notMem_empty _ h)), fun i => by
        refine Prod.ext rfl ?_; funext k hk; exact False.elim (Finset.notMem_empty _ hk),fun _ => rfl⟩
    have eq (U : View Plane L) (R : ∀ a, View Plane (I × D a)) :
        U.comap Prod.fst ⊔ (takeRows R ∅).comap (fun i : L × Picks D ∅ => (π i.1,i.2)) =
        U.comap g := by
      apply View.ext
      exact fun _ _ _ => ⟨fun l => l.1,fun h => ⟨h,fun k => False.elim
        (Finset.notMem_empty _ k.property)⟩⟩
    rw [eq,eq,Finset.sum_empty,add_zero]
    exact paid.reindex rows g
  | @insert a s ha ih =>
    intro L _ _ n π V' W' b z f e hv paid
    have prev := ih π hv paid
    have together := h a (fun i : L × Picks D s => π i.1)
      (V':= V'.comap Prod.fst ⊔ (takeRows R s).comap (fun i : L × Picks D s => (π i.1,i.2)))
      (W':= W'.comap Prod.fst ⊔ (takeRows R s).comap (fun i : L × Picks D s => (π i.1,i.2)))
      (fun _ _ _ u => hv u.1) prev
    have val := together.reindex rows (cut (D:=D) ha)
    rw [take_insert ha V' π R,take_insert ha W' π R] at val
    rw [Finset.sum_insert ha, add_comm (δ a), ← add_assoc]
    exact val

theorem Extends.join (rows : Direct.Table (G.map p)) (R : ∀ a, View Plane (I × D a))
    (δ : A → ℝ) (h : ∀ a, Extends p J V (R a) (δ a)) :
    Extends p J V
      (View.join fun a => (R a).comap (fun i : I × (∀ a,D a) => (i.1,i.2 a))) (∑ a, δ a) := by
  intro L _ _ n π V' W' b z f e hv paid
  let g : (L × (∀ a,D a)) ≃ (L × Picks D Finset.univ) :=
    ⟨fun i => (i.1, fun a _ => i.2 a), fun i => (i.1,fun a => i.2 a (Finset.mem_univ _)),
     fun _ => rfl,fun _ => rfl⟩
  have eq (U : View Plane L) (R : ∀ a, View Plane (I × D a)) :
      (U.comap Prod.fst ⊔ (takeRows R Finset.univ).comap (fun i : L × Picks D Finset.univ =>
        (π i.1, i.2))).comap g = U.comap Prod.fst ⊔
        (View.join fun a => (R a).comap (fun i : I × (∀ a,D a) => (i.1,i.2 a))).comap
          (fun i => (π i.1,i.2)) := by
    apply View.ext
    exact fun _ _ _ => ⟨fun h => ⟨h.1,fun a => h.2 ⟨a,Finset.mem_univ _⟩⟩,
      fun h => ⟨h.1,fun a => h.2 a.val⟩⟩
  have val := (family rows R δ h Finset.univ π hv paid).reindex rows g
  rw [eq,eq] at val
  exact val

end UniformDigits.BinaryInitial
