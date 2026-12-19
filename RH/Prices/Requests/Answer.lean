module
public import RH.Prices.Requests.SlotReplay

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {X : I → Plane}
  {T : Obj K I} {b : ℝ}

open Requests

/-- Every finite list of eventual deductions can be imposed in one rerun.
The price of the target is read after the list has been fixed. -/
theorem request_for {T : Obj K Plane} (nz : T ≠ 0) (d : Sites T)
    (P : (Obj K d.SlotOf → ℝ) → Prop)
    (all : ∀ r : Replies B d.X, ∀ᶠ w in atTop, P (r.price w)) :
    ∃ q : Request B T nz, ∀ b : ℝ, q.pay b →
      ∃ v : Obj K d.SlotOf → ℝ, (∀ x, 0 ≤ v x) ∧ P v ∧ v d.lift ≤ b := by
  let W := Requests B d.SlotOf
  let target := Menu.single d.lift (d.alive nz)
  let E := Finset.univ.image (fun p : d.SlotOf × d.SlotOf => edgeQuery K p.1 p.2)
  let s (w : W) := insert target (items w ∪ E)
  have edge (w : W) (i j) : edgeQuery K i j ∈ s w :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,j),Finset.mem_univ _,rfl⟩))
  have atom (w : W) (i) (h : i ∈ s w) : Menu.Atom i := by
    rcases Finset.mem_insert.mp h with rfl|t
    · exact Menu.atom _
    rcases Finset.mem_union.mp t with u|u
    · exact Requests.atoms w i u
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp u
    exact Menu.atom _
  let q (w : W) : Request B T nz :=
    ⟨d,s w,asks w,atom w,edge w,valid w,Finset.mem_insert_self ..⟩
  by_contra! bad
  have counter (w : W) : ∃ (v : Point (↥(s w))) (b : ℝ),
      Tests d.X (s w) (asks w) 0 (paint (s w) v) ∧ paint (s w) v target ≤ b ∧
      ∀ a : Obj K d.SlotOf → ℝ, (∀ x, 0 ≤ a x) → P a → b < a d.lift := by
    obtain ⟨b,⟨v,h,k⟩,fail⟩ := bad (q w)
    exact ⟨v,b,h,k,fail⟩
  choose z b h cost more using counter
  have present (i) (hi : Menu.Atom i) : ∀ᶠ w in atTop, i ∈ s w :=
    (Requests.add i hi).mono fun _ a => Finset.mem_insert_of_mem (Finset.mem_union_left _ a)
  let r := Replies.ofPages s z h present
  obtain ⟨w,p⟩ := (all r).exists
  have absurd := more w _ (r.nn w) p
  have eq : r.price w d.lift = paint (s w) (z w) target := dite_eq_left (d.alive nz)
  rw [eq] at absurd
  exact absurd.not_ge (cost w)

/-- The original sites give a ceiling independent of the extra sites
chosen for a price test. Compare both bounds on one feasible page. -/
theorem Card.upper {T : Obj K Plane} (t : Card B T) (seed : B.Seed) (nz : T ≠ 0) :
    t.value ≤ cap T := by
  let d := t.d
  let r := root T
  let f : r.SlotOf → d.SlotOf := d.index ∘ r.X
  have onRoot (i : r.SlotOf) : d.X (f i) = r.X i := by
    apply d.site
    have h : r.X i ∈ insert (0:Plane) ((∅ : Finset Plane) ∪ T.finite_supp.toFinset) :=
      (r.order i).property
    rcases Finset.mem_insert.mp h with eq|s
    · exact eq.symm ▸ d.hub
    exact d.cover (by simpa using s)
  have embed : Obj.map f r.lift = d.lift := by
    unfold f
    rw [← Obj.map_map,r.place]
  have both (v : Replies B d.X) :
      ∀ᶠ w in atTop, t.value ≤ v.price w d.lift ∧ v.price w d.lift ≤ cap T := by
    have hi := v.cap_on r.origin f r.lift (fun i => dist (r.X i) (r.X r.origin))
      fun i => Eventually.of_forall fun w => by rw [v.two,onRoot,onRoot]
    have lo := v.replay t.a d.X t.ok.2.1 t.ok.2.2 id (c:=1)
      zero_le_one (by intros; simp)
    rw [embed] at hi
    simp only [Obj.map_id,one_mul,t.ok.1] at lo
    exact lo.and hi
  obtain ⟨q,pay⟩ := request_for nz d
    (fun v => t.value ≤ v d.lift ∧ v d.lift ≤ cap T) both
  obtain ⟨v,pass⟩ := q.exists_table seed
  obtain ⟨_,_,⟨low,high⟩,_⟩ := pay _ ⟨v,pass,le_rfl⟩
  exact low.trans high

variable {T : Obj K Plane}

/-- A lower bound forced by a finite number of conditions can be entered
as a rational threshold in the next comparison. -/
theorem raise_price (nz : T ≠ 0) (d : Sites T) (b : ℚ)
    (high : ∀ r : Replies B d.X, ∀ᶠ w in atTop, (b:ℝ) < r.price w d.lift) :
    ∃ t : Card B T, t.a.value = b := by
  obtain ⟨q,pass⟩ := request_for nz d (fun v => (b:ℝ) < v d.lift) high
  apply q.increase
  intro paid
  obtain ⟨_,_,hi,lo⟩ := pass _ paid
  exact hi.not_ge lo

/-- If every finite price test could be improved by δ, we could
certify all the thresholds −r, 0, r, 2r, … for any rational 0 < r < δ.
The fixed set of original sites bounds every one of them. -/
theorem bounded (nz : T ≠ 0) (seed : B.Seed) {δ : ℝ} (pos : 0 < δ)
    (rise : ∀ t : Card B T, ∃ d : Sites T, ∀ r : Replies B d.X,
      ∀ᶠ w in atTop, t.value+δ < r.price w d.lift) : False := by
  obtain ⟨r,hr,hδ⟩ := exists_rat_btwn pos
  have climb (n : ℕ) : ∃ t : Card B T, t.a.value = (n:ℚ)*r-r := by
    induction n with
    | zero =>
      refine raise_price nz (root T) _ (fun v => Eventually.of_forall fun w => ?_)
      push_cast
      linarith only [hr,v.nn w (root T).lift]
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      obtain ⟨d,h⟩ := rise t
      refine raise_price nz d _ (fun v => (h v).mono fun w e => ?_)
      change (t.a.value:ℝ)+δ < _ at e
      rw [ht] at e
      push_cast at e ⊢
      linarith only [hδ,e]
  obtain ⟨m,hm⟩ := exists_nat_gt (cap T/(r:ℝ))
  obtain ⟨t,h⟩ := climb (m+1)
  have low := t.upper seed nz
  change (t.a.value:ℝ) ≤ cap T at low
  rw [h] at low
  push_cast at low
  linarith only [(div_lt_iff₀ hr).mp hm,low]

theorem half_replay {T : Obj K Plane} (t : Card B T) (d : Sites T)
    (inc : ∀ i, (1/2:ℝ) • t.d.X i ∈ d.P) (r : Replies B d.X) :
    ∀ᶠ w in atTop, t.value ≤ 2 * r.price w (Obj.map d.index (halfOf T)) := by
  let f := d.index ∘ ((1/2:ℝ) • ·) ∘ t.d.X
  have mid (i) : d.X (f i) = (1/2:ℝ) • t.d.X i := d.site (inc i)
  have metric (i j) : 2 * dist (d.X (f i)) (d.X (f j)) = dist (t.d.X i) (t.d.X j) := by
    rw [mid,mid,dist_smul₀,Real.norm_of_nonneg (by norm_num),← mul_assoc,
      show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  have paid := r.replay t.a t.d.X t.ok.2.1 t.ok.2.2 f (by norm_num : (0:ℝ) ≤ 2) metric
  rw [t.ok.1] at paid
  have eq : Obj.map f t.d.lift = Obj.map d.index (halfOf T) := by
    rw [show f = d.index ∘ ((1/2:ℝ) • ·) ∘ t.d.X from rfl,← Obj.map_map,
      ← Obj.map_map,t.d.place]
    rfl
  rwa [eq] at paid

end Certified.Kit.LocalSheet
