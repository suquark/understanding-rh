import RH.Digits.Parameters.UniformPrice
import RH.Geometry.Reflection.Lanes.IceRates
import RH.Geometry.Reflection.Lanes.IceTypes
import RH.Geometry.Reflection.Lanes.GateSum
import RH.Bounds.Cold.PairedHolds
import RH.Geometry.Reflection.Lanes.GateRealize
import RH.Tensor.Wires.Restriction

/-!
The word at the top of the vertical segment and the extra word at height one.
Forgetting copies on page one leaves an edge from the high point to the
second tip. The second-page edge returning to the high point costs H - 1.
-/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Topology Real Certified Certified.Watch
open LocalMirror.IceLane Twist
open scoped Classical

namespace UniformDigits.BinaryInitial

abbrev Input (n : ℕ) := (Fin n → ZMod 2) × Equiv.Perm (Fin n)

def controller (A : ℝ) : Finset Plane := {0, !₂[-3*A,0], !₂[3*A,0], !₂[0,-4*A]}

def wordSites (H : ℝ) : Finset Plane := {0, H • tip}

abbrev start (n : ℕ) (H : ℝ) : View Plane (Input n) :=
  baseView 2 n (controller H) (wordSites H)

abbrev word (n : ℕ) : Input n → Fin n → ZMod 2 := permuted

variable {Ω : Type*} {G : Filter Ω} {n : ℕ} {H : ℝ} {S K : Finset Plane}

theorem controlled {A : ℝ} (ha : 0 < A) : Controls (controller A) := by
  refine ⟨by simp [controller], ?_, ?_⟩
  · intro v hv
    simp only [controller, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [ha.le]
  · refine ⟨0, by simp [controller], !₂[0,-4*A], by simp [controller], ?_⟩
    intro h
    have := congrArg (fun p : Plane => p 1) h
    simp at this
    linarith

theorem word_width (hh : 0 ≤ H) :
    Flat.width (wordSites H) = H := by
  rw [wordSites,Flat.Cap.width_pair,dist_zero_left,norm_smul,Real.norm_of_nonneg hh,norm_tip,mul_one]

/-- The two-page cost is in bits per lane, before multiplying by log 2. -/
abbrev highEdge (S : Finset Plane) (H : ℝ) :=
  (Raw.edge (ZMod 2) (page1 S (H • tip)) (page2 S (H • tip)) (Fin 2)).obj

abbrev revealed (K S : Finset Plane) :=
  Raw.label (ZMod 2) (double (Subtype.val : K → Plane) tip S) (ZMod 2)

private theorem drop_to_edge (hq : H • tip ∈ K) :
    (revealed K S).obj.Res
      (Raw.edge (ZMod 2) (page1 S (H • tip)) (page2 S tip) (Fin 2)).obj := by
  have e : Fin 2 ≃ ZMod 2 := Fintype.equivOfCardEq (by simp [ZMod.card])
  rw [Raw.edge_equiv (ZMod 2) _ _ e, Raw.edge_label]
  apply Raw.label_drop
  rintro _ ⟨i,rfl⟩
  cases i
  · exact ⟨some ⟨_,hq⟩,rfl⟩
  · exact ⟨none,rfl⟩

theorem turn (J : Ice G (ZMod 2)) (hs : Controls S) (hn : 0 < n)
    (hq : H • tip ∈ K) (hh : 1 ≤ H) :
    ∀ᶠ u in G, perLane J u n (highEdge S H) ≤
      perLane J u n (revealed K S).obj + (H-1) := by
  have : Nonempty ↥S := ⟨⟨0,hs.origin⟩⟩
  let x := (Raw.edge (ZMod 2) (page1 S (H • tip)) (page2 S tip) (Fin 2)).obj
  let y := (Raw.edge (ZMod 2) tip (H • tip) (Fin 2)).obj
  have join : (x * Obj.map (page2 S) y).Res (highEdge S H) := by
    unfold x y
    rw [← Raw.map_obj, Raw.map_edge]
    exact wiring.join _ _ _ _
  have span : dist tip (H • tip) = H-1 := by
    rw [dist_comm, dist_eq_norm, show H • tip - tip = (H - 1) • tip by rw [sub_smul, one_smul], norm_smul, norm_tip,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hh), mul_one]
  have nx : x ≠ 0 := Raw.edge_ne _ _ _ _
  have ny : y ≠ 0 := Raw.edge_ne _ _ _ _
  filter_upwards [per_res J (N:=n) join, per_factor J hn nx ny (.inr rfl),
    per_res J (S:=S) (N:=n) (drop_to_edge hq), J.score_edge tip (H • tip)]
    with u a b d e
  change J.score u y = _ at e
  rw [b,e,span] at a
  exact a.trans (add_le_add_left d _)

/-- At the center the pair of labels is known. Forgetting center copies
gives exactly the uncentered twist. This direction needs no extra reveal. -/
theorem cost_to_center (J : Ice G (ZMod 2)) (hs : Controls S) (hn : 0 < n) :
    ∀ᶠ u in G,
      (n * perLane J u n (revealed K S).obj +
          Flat.width S * bits (Equiv.Perm (Fin n))) * UniformPrice.c ≤
      J.center (baseView 2 n S K ⊔ View.copy tip permuted) u := by
  have : Nonempty ↥S := ⟨⟨0,hs.origin⟩⟩
  let V := baseView 2 n S K ⊔ View.copy tip permuted
  filter_upwards [LocalMirror.IceLane.cost_eq J (full (Fin n))
    (Raw.label_ne (ZMod 2) (double (Subtype.val : K → Plane) tip S) (ZMod 2)),
    J.realized (S:=S) (K₁:=K) (n:=n) tip,
    eventually_map.mp (Direct.seat_mono J.width_reading (show V ≤ V.center from le_sup_left))]
    with u a b d
  change Direct.seat (J.score u) V ≤ Direct.valueAt (J.score u) V at d
  rw [J.score_center] at d
  rw [twist_mirror _ _ hs.tip_notMem] at a
  unfold perLane revealed
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), a, sub_add_cancel]
  exact b.ge.trans d

/-- This computation uses the actual common assignment set at O, with
the same price in either field even though its words have two letters. -/
theorem raw_cost {k : Type} [Field k] (J : Ice G k) (n : ℕ)
    (H : ℝ) :
    ∀ᶠ u in G, J.center (start n H) u =
      Flat.width (wordSites H) * (n * UniformPrice.c) +
        Flat.width (controller H) * Real.log n.factorial := by
  let Y := View.copies (wordSites H) (id : (Fin n → ZMod 2) → Fin n → ZMod 2)
  let P := View.copies (controller H)
    (id : Equiv.Perm (Fin n) → Equiv.Perm (Fin n))
  have hy : (0:Plane) ∈ wordSites H := by simp [wordSites]
  have hp : (0:Plane) ∈ controller H := by simp [controller]
  filter_upwards [J.center_prod Y P,
    J.center_copies_width (Fin n → ZMod 2) (wordSites H),
    J.center_copies_width (Equiv.Perm (Fin n)) (controller H)] with u prod y p
  change J.center Y u = _ at y
  change J.center P u = _ at p
  rw [show start n H = Y.prod P by rfl, prod, y, p, Cell.width_hull_of_zero_mem hy,
    Cell.width_hull_of_zero_mem hp]
  simp [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_perm, Real.log_pow, UniformPrice.c]

end UniformDigits.BinaryInitial
