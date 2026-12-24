module
public import Supplement.Matrix.MatrixWords
import Mathlib.Tactic.Linarith
/-! Split one wire by its total valuation. An occupied fibre can be
selected on both legs. Conversely the inclusion matrices insert zeros. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real Function
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))
variable [Fintype I]

def groups (e : I → ℕ) : Finset ℕ := Finset.univ.image e

abbrev Fibre (e : I → ℕ) (t : ℕ) := {i // e i = t}

theorem occupied {e : I → ℕ} {t : ℕ} (ht : t ∈ groups e) : Nonempty (Fibre e t) := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
  exact ⟨⟨i,hi⟩⟩

omit [Fintype I] in
theorem selected (a b : Plane) (s : I → K) (e : I → ℕ) (t : ℕ) [Finite I] :
    ∀ᶠ u in G,
      read (r.val u) (Layout.wire a b (Fibre e t)) (diag (s ∘ Subtype.val)) ≤
      read (r.val u) (Layout.wire a b I) (diag s) := by
  let g : Fibre e t → I := Subtype.val
  have h : (Layout.wire a b (Fibre e t)).Local (Layout.wire a b I) (Prod.map g g) :=
    fun _ _ _ z => ⟨fun l => congrArg g (z.1 l),fun l => congrArg g (z.2 l)⟩
  have eq : diag s ∘ Prod.map g g = diag (s ∘ g) := by
    ext z
    simp [diag,g,Subtype.val_inj]
  filter_upwards [r.laws.pull (diag s) h] with u h
  rwa [eq] at h

def block (s : I → K) (e : I → ℕ) (t : ℕ) (z : I × I) : K :=
  if e z.1 = t then diag s z else 0

theorem padded (a b : Plane) (s : I → K) (e : I → ℕ) (t : ℕ) :
    ∀ᶠ u in G,
      read (r.val u) (Layout.wire a b I) (block s e t) ≤
      read (r.val u) (Layout.wire a b (Fibre e t)) (diag (s ∘ Subtype.val)) := by
  let g : Fibre e t → I := Subtype.val
  let L := Layout.wire a b (Fibre e t)
  let M := Layout.wire a b I
  have h : L.Local M (Prod.map g g) :=
    fun _ _ _ z => ⟨fun l => congrArg g (z.1 l),fun l => congrArg g (z.2 l)⟩
  refine r.laws.contract (Layout.pure_eq (h.comp (L.local_fst M)) (L.local_snd M)) ?_ ?_
  · intro z; split <;> simp
  intro z
  by_cases hz : e z.1 = t ∧ e z.2 = t
  · let y : Fibre e t × Fibre e t := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
    rw [Finset.sum_eq_single y]
    · have hdec : Prod.map g g y = z := rfl
      simp [hdec,block,hz.1,diag,y,Subtype.ext_iff,g]
    · intro w _ ne
      have n : Prod.map g g w ≠ z := fun eq => ne
        (Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq)))
      simp [n]
    · simp
  have hzero : block s e t z = 0 := by
    by_cases he : e z.1 = t
    · have ne : z.1 ≠ z.2 := by
        intro eq
        exact hz ⟨he,eq ▸ he⟩
      simp [block,diag,ne]
    simp [block,he]
  rw [hzero]
  symm
  apply Finset.sum_eq_zero
  intro w _
  have n : Prod.map g g w ≠ z := by
    rintro rfl
    exact hz ⟨w.1.property,w.2.property⟩
  simp [n]

theorem block_sum (s : I → K) (e : I → ℕ) :
    (∑ t : ↥(groups e), block s e t.val) = diag s := by
  funext z
  let t : ↥(groups e) := ⟨e z.1,Finset.mem_image_of_mem e (Finset.mem_univ _)⟩
  rw [Finset.sum_apply,Finset.sum_eq_single t]
  · simp [block,t]
  · intro w _ ne
    have h : e z.1 ≠ w.val := fun eq => ne (Subtype.ext eq.symm)
    simp [block,h]
  · simp

def pair (a b : Plane) : Finset Plane := {a,b}

theorem compare (a b : Plane) (s : I → K) (e : I → ℕ)
    (hs : ∀ i, s i ≠ 0) {c : ℝ} (rate : ∀ i, log (v (s i)) = -(c * (e i:ℝ)))
    (cal : r.Calibrated) {δ C D : ℝ} (hd : 0 < δ)
    (upper : ∀ t ∈ groups e, dist a b * log (Nat.card (Fibre e t)) - c*t ≤ C)
    (lower : ∃ t ∈ groups e, D ≤ dist a b * log (Nat.card (Fibre e t)) - c*t) :
    ∀ᶠ u in G,
      (↑(D - δ) : WithBot ℝ) ≤ read (r.val u) (Layout.wire a b I) (diag s) ∧
      read (r.val u) (Layout.wire a b I) (diag s) ≤
        ↑(C + δ + Ground.tax r.width (pair a b) (groups e).card) := by
  have small (t) (h : t ∈ groups e) :
      ∀ᶠ u in G, |r.real (Layout.wire a b (Fibre e t)) (diag (s ∘ Subtype.val)) u -
        (dist a b * log (Nat.card (Fibre e t)) - c*t)| ≤ δ := by
    have := occupied h
    rw [sub_eq_add_neg]
    exact flat r (I:=Fibre e t) a b (s ∘ Subtype.val) (C:=-(c*t)) (fun i => hs i.val) (fun i => by simp only [comp_apply,rate,i.property]) cal hd
  have caps (t : ↥(groups e)) : ∀ᶠ u in G,
      read (r.val u) (Layout.wire a b I) (block s e t.val) ≤ (↑(C + δ) : WithBot ℝ) := by
    have := occupied t.property
    filter_upwards [padded r a b s e t.val,small t.val t.property] with u hu hp
    apply hu.trans
    rw [read_diag r (I:=Fibre e t) a b (s ∘ Subtype.val) (fun i => hs i.val),WithBot.coe_le_coe]
    linarith only [(abs_le.mp hp).2, upper t.val t.property]
  obtain ⟨t,ht,lt⟩ := lower
  have := occupied ht
  have cover : (Layout.wire a b I).supp ⊆ pair a b := by
    refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    · exact (Layout.supp_atom a I).trans (by simp [pair])
    exact (Layout.supp_atom b I).trans (by simp [pair])
  have total := r.laws.combine (s:=pair a b) (by simp [pair]) _ cover (fun _ => ↑(C+δ))
    (fun i : ↥(groups e) => block s e i.val) caps
  rw [block_sum,Fintype.card_coe] at total
  filter_upwards [total,selected r a b s e t,small t ht] with u high low price
  constructor
  · apply le_trans _ low
    rw [read_diag r (I:=Fibre e t) a b (s ∘ Subtype.val) (fun i => hs i.val),WithBot.coe_le_coe]
    linarith only [(abs_le.mp price).1,lt]
  rwa [WithBot.coe_add]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
