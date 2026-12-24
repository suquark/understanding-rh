-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Unified.UnifiedBase

/-! A request fixes every test before the prices are chosen.
Adding coordinates never requires changing the statement of a previous test. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
open Setting FiniteRows
variable {K : Subfield ℂ} [NumberField K]

structure Item (d : Task K) where
  v : ↥d.primes
  B : Finset Plane
  rat : RationalSites B
  t : LocalTest (Obj K Plane)
  real : AtPrime B v.val t
  grid : hits t

abbrev Edge := {e : Plane × Plane // fixed e.1 ∧ fixed e.2}

abbrev Local (d : Task K) := ↥d.primes → Page K

def Asked (d : Task K) (I : Finset (Item d)) (E : Finset Edge)
    (δ : ℝ) (H : Page K) (P : Local d) :=
  -δ ≤ recorded (d.hat H) P d.target d.mass ∧
  (∀ e ∈ E, -δ ≤ recorded (d.hat H) P (segment K e.val) 1) ∧
  ∀ i ∈ I, i.t.loss i.v.val.resPrime.val (d.hat H) (P i.v) ≤ δ

open Words in
theorem local_supply (Z : Kit K) (funded : PanelFunded Z) (d : Task K)
    (I : Finset (Item d)) (E : Finset Edge) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in paper Z, ∃ P, Asked d I E δ (fun i => p i * Real.log 2) P := by
  obtain ⟨B,X,_,L,z,hB,sites,live,target,m⟩ := d.prop
  let a : Lot K := {X:=X, L:=L, z:=z, live:=live}
  let l := fun e : ↥E => e.val.val
  let s := fun e : ↥E => ({e.val.val.1,e.val.val.2} : Finset Plane)
  let A := Finset.univ.biUnion (fun i : ↥I => i.val.B)
  let F := Finset.univ.biUnion s
  have ra : RationalSites A := union_all _ fun i => i.val.rat
  have rf : RationalSites F := by
    apply union_all
    intro e
    apply rat_iff.mpr
    simpa [s] using e.val.prop
  have inAll (e : ↥E) : s e ⊆ (B ∪ A) ∪ F := fun _ h =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ e,h⟩)
  have inB : B ⊆ (B ∪ A) ∪ F := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  let D := B ∪ A ∪ F
  have inTest (i : ↥I) : i.val.B ⊆ D := fun _ h => Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
  have rat : RationalSites D := union (union hB ra) rf
  have old (e : ↥E) : (l e).1 ∈ D ∧ (l e).2 ∈ D :=
    ⟨inAll e (by simp [l,s]),inAll e (by simp [l,s])⟩
  have loc : a.L.supp ⊆ D := sites.trans inB
  let u := ⌈1/δ⌉₊
  let n := Words.length u a.mass (Fintype.card ↥E)
  let k := Words.weight u a.mass (Fintype.card ↥E)
  have cap : 1 ≤ (u:ℝ)*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  obtain ⟨hn,hk,cost⟩ := Words.setup a.positive (Fintype.card ↥E) hd cap
  -- Cover the translates of the target, the two ends of every wire and
  -- each item's own support before selecting the successful translate.
  let shifts := Finset.univ.image (shift l (n:=n))
  let Y := (shifts.product D).image (fun t => t.2+t.1)
  let S := insert 0 Y
  have ok : RationalSites S := (rat.shifted (rational l n rat old)).insert_zero
  have inc (v : E → Fin n) (i) (hi : i ∈ D) : i + shift l v ∈ S := by
    refine Finset.mem_insert_of_mem ?_
    exact Finset.mem_image.mpr ⟨(shift l v,i),Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v),hi⟩,rfl⟩
  obtain ⟨t,cover,gain⟩ := collect l a n k hn inc loc old
  obtain ⟨coords,same⟩ := ok.coordinates
  -- One integral cap covers the original sites and their normalized costs.
  let R := Depth.factorQ d.rate
  have factor : 1 ≤ d.rate * (R:ℚ) := by
    apply (div_le_iff₀' d.rate_pos).mp
    exact Depth.inv_le_factorQ _
  have box := RationalSites.radius_spec coords Subtype.val same
  let desk : Desk K :=
    { X := t.X
      L := t.L
      z := t.z
      live := t.live
      S := S
      y := ⟨0,Finset.mem_insert_self ..⟩
      cover := cover
      M := RationalSites.radius coords * R
      box := box.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Depth.one_le_factorQ _)))
      s := d.primes
      rate := d.rate
      rate_pos := d.rate_pos
      scaled_box := box.trans (by
        rw [Nat.cast_mul,mul_left_comm]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast factor)) }
  have paid : Under (desk.requests Z) (fun _ => 0) (fun u => t.pay u) := by
    intro _ h
    filter_upwards [desk.score Z h] with u ok'
    exact neg_le_iff_add_nonneg'.mp ok'
  have win := victory l a desk Z k hn hd hk cost inc loc old (paid.trans (gain desk Z))
  have tests := eventually_all.mpr fun w : ↥E → Fin n => eventually_all.mpr fun i : ↥I =>
    desk.move_test Z i.val.v (shift l w) (fun j hj => inc w j (inTest i hj)) i.val.real hd
  filter_upwards [desk.obtain_page Z funded (win.and tests)] with p ⟨page,e,⟨w,goal,lines⟩,rules⟩
  have sameH : page.H = d.hat (fun i => p i * Real.log 2) := by
    funext i
    rw [Desk.PageData.H,e,Desk.inUnits,div_mul_eq_mul_div]
    rfl
  refine ⟨fun v => page.P v ∘ Desk.translate (shift l w), ?_⟩
  rw [Asked,←sameH]
  exact ⟨by rw [Task.target,Task.mass,target,m]; exact neg_le.mp goal,
    fun i hi => neg_le.mp (lines ⟨i,hi⟩),fun i hi => rules w ⟨i,hi⟩⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
end
