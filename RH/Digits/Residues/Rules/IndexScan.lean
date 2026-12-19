module
public import RH.Digits.Residues.Rules.IndexMesh

/-! Transfer products, restrictions and sums to arbitrary real sites. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Heat Topology
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {x y : PriceDescent.Live (ZMod p) Plane}

lemma times (x y : PriceDescent.Live (ZMod p) Plane) :
    ∀ᶠ z in scans p, readAt z (x*y) = readAt z x + readAt z y := by
  rw [scanning]
  refine Eventually.of_forall fun n => ?_
  obtain ⟨a,ha⟩ := represented n x
  obtain ⟨b,hb⟩ := represented n y
  have eq : send (RationalOnly.site n) (x*y) = send (RationalOnly.site n) x * send (RationalOnly.site n) y := Subtype.ext (map_mul ..)
  filter_upwards [active (.inl (a,b))] with u h
  have g : Reads u (.eq (.var (product a b)) (.plus (.var a) (.var b))) := h.1
  simp only [Reads,Test.eq_ok,Lin.eval,Function.comp_apply,product_ok,ha,hb,abs_nonpos_iff,sub_eq_zero] at g
  change u (send (RationalOnly.site n) (x*y)) = _
  rw [eq]
  exact g

private lemma register (a b : PrimeTable p) (h : a.name.val.Res b.name.val) :
    ∀ᶠ u in pool p, u b.name ≤ u a.name := by
  exact levels.mpr ((enforced a b h).mono fun _ step x => step (x ∘ PrimeTable.name))

lemma restriction (law : x.val.Res y.val) :
    ∀ᶠ z in scans p, readAt z y ≤ readAt z x := by
  rw [scanning]
  refine Eventually.of_forall fun n => ?_
  obtain ⟨a,ha⟩ := represented n x
  obtain ⟨b,hb⟩ := represented n y
  have h := register a b (by rw [ha,hb]; exact law.map _)
  rwa [ha,hb] at h

lemma operations (p : ℕ) [Fact p.Prime] :
    ProductKernel (scans p) (trivAV (ZMod p)) readAt where
  mul := times
  kernel := by
    rintro x y ⟨L,M,T,U,ht,hu,f,pure,_,eq⟩
    exact restriction (Obj.res_obj.mpr ((Layout.res_iff ..).mpr ⟨f,pure,eq⟩))

open Real

/-- Use the same wire interval and mesh limit as on the ground field.
The two elementary operations already recover all nonempty alphabets. -/
lemma crossing (p : ℕ) [Fact p.Prime] : Wires (scans p) readAt := by
  intro x y A _ _
  apply near_link (operations p) x y dist_nonneg
  intro δ hd
  rw [scanning,← Nat.cast_ofNat (R:=ℝ) (n:=3)]
  apply RationalOnly.wire_limit (G:=pool p) (k:=3) x y
    (fun n t => readAt (n,t) (link (ZMod p) x y (Fin 3))) hd
  intro n
  let u : Fin 2 → Grid := ![gridAt n x,gridAt n y]
  have eq : send (RationalOnly.site n) (link (ZMod p) x y (Fin 3)) =
      link (ZMod p) (Survey.site (u 0)) (Survey.site (u 1)) (Fin 3) := by
    apply Subtype.ext
    change Obj.map _ (Raw.edge (ZMod p) _ _ _).obj = (Raw.edge (ZMod p) _ _ _).obj
    rw [← Raw.map_obj,Raw.map_edge]
    rfl
  filter_upwards [active (p:=p) (.inr (.inl (u,n)))] with t row
  have bound := RationalOnly.Request.quote u 3 n (Diagonal.labelColumn p u 3) (t ∘ PrimeTable.name) row
  rw [Function.comp_apply,Diagonal.identifies_edge _ _ _ (Equiv.refl _),← eq] at bound
  exact bound

lemma add {x y z : PriceDescent.Live (ZMod p) Plane} {c : ℝ}
    (h : SumRow (ZMod p) Flat.width x y z c) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in scans p, readAt u x ≤ max (readAt u y) (readAt u z) + c + δ := by
  obtain ⟨s,hs,L,sub,T,U,ht,hu,hab⟩ := h
  have cost := header_upper (read_wires times (fun h => restriction h) (crossing p))
    s hs (Fin 2) hd
  rw [Nat.card_fin,Nat.cast_ofNat,scanning] at cost
  rw [scanning]
  filter_upwards [cost] with n price
  obtain ⟨c,e,h,_,_⟩ := RawCode.represents (RingEquiv.refl ℚ) (L.map (gridAt n)) 0
  have fit : RationalRead.support c ⊆ s.image (gridAt n) := by
    intro i hi
    rw [support_iff,h,Layout.supp_comap,Layout.supp_map] at hi
    obtain ⟨a,g,rfl⟩ := hi
    exact Finset.mem_image_of_mem _ (sub g)
  have ne (v : _ → ZMod p) (g : v ≠ 0) : v ∘ e ≠ 0 := fun t =>
    g (funext fun i => by simpa using congrFun t (e.symm i))
  have a := ne T ht
  have b := ne U hu
  have ab : T ∘ e + U ∘ e ≠ 0 := ne (T+U) hab
  obtain ⟨v,hv⟩ := represented n (Ice.header (ZMod p) s (Fin 2))
  have take : v.name.val.Res (fee p c).name.val := by
    rw [hv,fee_ok]
    change (Obj.map (RationalOnly.site n) (Raw.label (ZMod p) (Subtype.val : s → Plane) (Fin 2)).obj).Res
      (Raw.label (ZMod p) (Subtype.val : ↥(sites (support c)) → Plane) (Fin 2)).obj
    rw [← Raw.map_obj,Raw.map_label]
    refine Raw.label_drop _ ?_
    rintro _ ⟨i,rfl⟩
    obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp i.property
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (fit hg)
    exact ⟨⟨w,hw⟩,eq⟩
  filter_upwards [price,register v _ take,active (.inl (column c _ a,column c _ b))] with u q le g
  rw [hv] at le
  have j : Reads u (combine (column c _ a) (column c _ b)) := g.2
  rw [combine_columns] at j
  have r := (reads_join a b ab u).mp j
  rw [indexed L e h (T+U) hab ab rfl,indexed L e h T ht a rfl,
    indexed L e h U hu b rfl] at r
  rw [add_assoc]
  exact r.trans (add_le_add_right (le.trans q) _)

end ExactPrice.Residue.Room.Length
end
