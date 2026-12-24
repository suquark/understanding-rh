import Supplement.Sector.TicketWords
import Mathlib.Logic.Encodable.Pi

/- Store every observation made at a rational site in one colour. A label
   at the origin and any row or power assigned there coexist in this tuple. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget

namespace TicketInput

variable {L I J K : Type} [Encodable L] [Fintype I] [Encodable I]

private def remember (p : Prop) [Decidable p] (a : ℕ) := if p then a else 0

private theorem remember_eq (p : Prop) [Decidable p] (a b : ℕ) :
    remember p a = remember p b ↔ (p → a = b) := by
  by_cases h : p <;> simp [remember, h]

def sectorSites (P : Placed L) (R : Profile I) (N : ℕ) (a d : I → ℕ) :
    Placed ((Fin N → L) × Assignments N a d) where
  sites := insert 0 (P.sites ∪ Finset.univ.image R.row ∪ Finset.univ.image R.tap)
  color g x := Encodable.encode fun k : Fin N =>
    (remember (g = 0) (Encodable.encode (x.1 k)),
     remember (g ∈ P.sites) (P.color g (x.1 k)),
     fun i : I =>
      (remember (g = R.row i) (degree x.2 k i),
       remember (g = R.tap i) (power x.2 k i)))

private theorem colour_eq (P : Placed L) (R : Profile I) {N : ℕ} {a d : I → ℕ}
    (g : Grid) (x y : (Fin N → L) × Assignments N a d) :
    (sectorSites P R N a d).color g x = (sectorSites P R N a d).color g y ↔
      ∀ k : Fin N, (g = 0 → x.1 k = y.1 k) ∧
        (g ∈ P.sites → P.color g (x.1 k) = P.color g (y.1 k)) ∧
        ∀ i, (g = R.row i → degree x.2 k i = degree y.2 k i) ∧
             (g = R.tap i → power x.2 k i = power y.2 k i) := by
  simp only [sectorSites, Encodable.encode_injective.eq_iff, funext_iff,
    Prod.mk.injEq, remember_eq]

variable {X : Type} [Finite X] [Finite J]

theorem sectorSites_ok (P : Placed L) (R : Profile I) (B : Graded K L X J)
    (er : I ≃ X) (et : I ≃ J) (hP : P.Names B.label)
    (hT : ∀ i, Survey.site (R.tap i) = B.tap (et i))
    (hR : ∀ i, Survey.site (R.row i) = B.row (er i))
    (N : ℕ) (D : Graded.Deg X J) :
    let φ := Equiv.prodCongr (Equiv.refl (Fin N → L)) (assignEquiv er et N D)
    let q := sectorSites P R N (D.2 ∘ et) (D.1 ∘ er)
    ∀ u x y, (B.sectorView N D).rel u (φ x) (φ y) ↔
      ∀ g ∈ q.sites, Survey.site g = u → q.color g x = q.color g y := by
  intro φ q u x y
  have h0 : Survey.site 0 = 0 := by ext i; simp [Survey.site]
  let w := assignEquiv er et N D
  change ((∀ k, B.label.rel u (x.1 k) (y.1 k) ∧ (u = 0 → x.1 k = y.1 k)) ∧
          ∀ k, (∀ j, u = B.row j → (w x.2 k).1 j = (w y.2 k).1 j) ∧
               (∀ j, u = B.tap j → (w x.2 k).2 j = (w y.2 k).2 j)) ↔ _
  constructor
  · rintro ⟨labels,legs⟩ g _ hg
    apply (colour_eq P R g x y).mpr
    intro k
    refine ⟨fun eq => (labels k).2 (hg.symm.trans ((congrArg Survey.site eq).trans h0)),
      fun h => (hP u _ _).mp (labels k).1 g h hg, fun i => ⟨?_,?_⟩⟩
    · intro h
      rw [degree_eq,degree_eq]
      exact (legs k).1 (er i) (hg.symm.trans ((congrArg Survey.site h).trans (hR i)))
    · intro h
      rw [power_eq,power_eq]
      exact (legs k).2 (et i) (hg.symm.trans ((congrArg Survey.site h).trans (hT i)))
  · intro h
    have atG (g : Grid) (hm : g ∈ q.sites) (hg : Survey.site g = u) :=
      (colour_eq P R g x y).mp (h g hm hg)
    constructor
    · intro k
      refine ⟨(hP u _ _).mpr ?_,fun hu => (atG 0 (by simp [q,sectorSites]) (h0.trans hu.symm) k).1 rfl⟩
      intro g hm hg
      exact (atG g (by simp [q,sectorSites,hm]) hg k).2.1 hm
    · intro k
      constructor
      · intro j hj
        obtain ⟨i,rfl⟩ := er.surjective j
        have m : R.row i ∈ q.sites := by
          simp only [q,sectorSites,Finset.mem_insert,Finset.mem_union]
          exact .inr (.inl (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        have a := (atG _ m ((hR i).trans hj.symm) k).2.2 i
        exact (degree_eq er et N D x.2 k i).symm.trans ((a.1 rfl).trans (degree_eq er et N D y.2 k i))
      · intro j hj
        obtain ⟨i,rfl⟩ := et.surjective j
        have m : R.tap i ∈ q.sites := by
          simp only [q,sectorSites,Finset.mem_insert,Finset.mem_union]
          exact .inr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have a := (atG _ m ((hT i).trans hj.symm) k).2.2 i
        exact (power_eq er et N D x.2 k i).symm.trans ((a.2 rfl).trans (power_eq er et N D y.2 k i))

end TicketInput
