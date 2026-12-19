module
public import RH.Coefficients.FiniteCuts.Products.TransferCore

/-! A cell is a region of the ordinary real plane. It need not be bounded.
Only the polynomials that occur in the finite calculation have to be split. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Bose Set

variable {R L X I : Type} [CommRing R] {T : Bose R L X} {p i : ℕ}
    {G : ℝ} {x y : Signal R L X} {A B : Set Plane} {D : I → Set Plane}

/-- The profile supplies a certificate outside the cell. -/
structure Piece (T : Bose R L X) (G : ℝ) (A : Set Plane) (x : Signal R L X) : Prop where
  tap : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ z, f z < G → z ∈ A
  off : 0 ∉ A → ∀ l, MvPolynomial.constantCoeff (x l) = 0

theorem Piece.center (h : Piece T G A x) : T.Taps x 0 := by
  obtain ⟨f, hf, nn, _⟩ := h.tap
  exact hf.2 0 (by rwa [Pair.pl_zero])

theorem Piece.outside (h : Piece T G A x) : On T p i G Aᶜ x := by
  obtain ⟨f, hf, _, loc⟩ := h.tap
  exact ⟨f, .read hf.read, fun z hz => le_of_not_gt fun hlt => hz (loc z hlt)⟩

/-- The intercept is high enough even if the tag is certified at exactly G. -/
theorem Piece.high (h : Piece T G A x) (hz : 0 ∉ A) :
    ∃ a : Pair, T.Taps x a ∧ G ≤ a.b := by
  obtain ⟨f, hf, _, loc⟩ := h.tap
  have above : G ≤ f 0 := le_of_not_gt fun hlt => hz (loc 0 hlt)
  obtain ⟨S, hS, he⟩ := hf.1
  rw [he, PL.sup'_apply, Finset.le_sup'_iff] at above
  obtain ⟨a, ha, high⟩ := above
  exact ⟨a, hf.2 a (by rw [he]; exact Finset.le_sup' Pair.pl ha), by simpa using high⟩

theorem Piece.product_outside (hx : Piece T G A x) (hy : Piece T G B y)
    {U : Set Plane} (apart : ∀ u ∈ A, ∀ v ∈ B, u+v ∉ U) :
    On T p i G U (x*y) := by
  obtain ⟨f, hf, nf, fx⟩ := hx.tap
  obtain ⟨g, hg, ng, gy⟩ := hy.tap
  have hc := PL.finiteConv_of_nonneg nf ng
  refine ⟨_, .read (hf.mul hg hc).read, ?_⟩
  intro z hz
  apply le_of_not_gt
  intro lt
  obtain ⟨u,v,e,he⟩ := hc.attain z
  have hlt : f u + g v < G := he.ge.trans_lt lt
  have hu := fx u ((le_add_of_nonneg_right (ng v)).trans_lt hlt)
  have hv := gy v ((le_add_of_nonneg_left (nf u)).trans_lt hlt)
  exact apart u hu v hv (by rwa [e])

variable [Fintype I] {u v : I → Signal R L X}

/-- The summands add to the original signal. A boundary point need not be
assigned to a cell. Every piece already passes outside its own strict cell. -/
structure Split (T : Bose R L X) (G : ℝ) (D : I → Set Plane)
    (x : Signal R L X) (u : I → Signal R L X) : Prop where
  total : ∑ s, u s = x
  disj : ∀ s t, t ≠ s → Disjoint (D s) (D t)
  loc : ∀ s, Piece T G (D s) (u s)

theorem isolate {s : I} (total : ∑ t, u t = x)
    (disj : ∀ t, t ≠ s → Disjoint (D s) (D t))
    (walls : ∀ t, On T p i G (D t)ᶜ (u t))
    (h : On T p i G A x) : On T p i G A (u s) := by
  classical
  have rest : On T p i G (D s) (∑ t ∈ Finset.univ.erase s, u t) := by
    refine On.sum fun t ht => (walls t).mono ?_
    exact fun _ hp => disjoint_left.mp (disj t (Finset.mem_erase.mp ht).1) hp
  have here := (h.mono (inter_subset_left (t := D s))).add
    (rest.neg.mono inter_subset_right)
  rw [← total, ← Finset.add_sum_erase _ u (Finset.mem_univ s),
      add_neg_cancel_right] at here
  apply (here.union (walls s)).mono
  exact fun z hz => (Classical.em (z ∈ D s)).imp (fun hs => ⟨hz,hs⟩) id

theorem Split.part (h : Split T G D x u) (s : I) (good : On T p i G A x) :
    On T p i G A (u s) :=
  isolate h.total (h.disj s) (fun t => (h.loc t).outside) good

theorem Split.miss (h : Split T G D x u) (s : I) (good : On T p i G Aᶜ x)
    (clear : ∀ z ∈ D s, z ∉ A) : T.Tag p i (u s) (.const G) := by
  apply On.full
  apply ((h.part s good).union (h.loc s).outside).mono
  intro z _
  exact (Classical.em (z ∈ D s)).imp (fun hz => clear z hz) id

/-- A certified relation survives the same cut on two inputs. -/
theorem Split.difference (hx : Split T G D x u) (hy : Split T G D y v)
    (s : I) (good : On T p i G A (x-y)) : On T p i G A (u s - v s) := by
  refine isolate (u := fun t => u t - v t) (by rw [Finset.sum_sub_distrib, hx.total,
    hy.total]) (hx.disj s) (fun t => ?_) good
  rw [sub_eq_add_neg]
  exact (hx.loc t).outside.add (hy.loc t).outside.neg

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
