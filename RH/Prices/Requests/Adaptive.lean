module
public import RH.Prices.Requests.AllSites

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K : Type} [Field K] {B : Kit K} {T : Obj K Plane} {b : ℝ}

structure Request (B : Kit K) (T : Obj K Plane) (nz : T ≠ 0) where
  d : Sites T
  s : Finset (Item K d.SlotOf)
  e : Checks K d.SlotOf
  atom : ∀ i ∈ s, Menu.Atom i
  edge : ∀ i j, edgeQuery K i j ∈ s
  ask : ∀ p ∈ e, (B.rules d.SlotOf).use p.1 p.2
  hit : Menu.single d.lift (d.alive nz) ∈ s

variable {nz : T ≠ 0}

namespace Request
variable (q : Request B T nz)
abbrev target := Menu.single q.d.lift (q.d.alive nz)
abbrev terms (ε : ℝ) (v : Point (↥q.s)) :=
  Tests q.d.X q.s q.e ε (paint q.s v)
def pay (b : ℝ) := ∃ v, q.terms 0 v ∧ paint q.s v q.target ≤ b


/-- Number the finite comparisons once. At the same precision we either
read a feasible table or get a certified lower bound at a proposed price.
No optimal table has to be found. -/
theorem issue {η : ℝ} (pos : 0 < η) :
    (B.Seed → ∃ y, q.terms η y) ∧
    ∀ b : ℚ, (∀ y, q.terms η y → (b:ℝ) < paint q.s y q.target) →
      ∃ t : Card B T, t.a.value = b := by
  let d := q.d
  obtain ⟨a,x,ix,rep,slot,book⟩ := number q.atom q.edge q.ask
  obtain ⟨Y,eq⟩ := d.lift.exists_rep
  let M := Fintype.card d.SlotOf * (Ticket.widthBits (Nat.card Y.X):ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨δ,lo,hi⟩ := exists_rat_btwn (show 0 < η/4 by positivity)
  have hp : 0 < δ := by exact_mod_cast lo
  let γ := min ((δ:ℝ)/4) ((1/64)/(M+1))
  have gp : 0 < γ := lt_min (by positivity) (by positivity)
  choose u hu using fun i => Metric.denseRange_iff.mp Survey.dense (d.X i) _ gp
  have read (y) (hy : a.close u (2*δ) y) : q.terms η (fun i => y (ix i.val)) := by
    refine book _ hy.1 hy.2.1 hy.2.2.1 _ _ pos.le (fun i j => ?_)
    have close (i) : dist (d.X i) (Survey.site (u i)) < (δ:ℝ)/4 :=
      (hu i).trans_le (min_le_left _ _)
    have k := shift_dist (close i) (close j)
    have f := hy.2.2.2 i j
    change |y (a.edge i j) - dist (Survey.site (u i)) (Survey.site (u j))| ≤ ((2*δ:ℚ):ℝ) at f
    push_cast at f
    change |y (a.edge i j) - dist (d.X i) (d.X j)| ≤ η
    exact abs_le.mpr (by constructor <;> linarith only [hi,lo,abs_le.mp k,abs_le.mp f])
  constructor
  · intro seed
    obtain ⟨y,hy⟩ := seed u (2*δ) (by positivity) a x rep
    exact ⟨_,read y hy⟩
  intro b high
  have pass : (a.page u δ (ix q.target) b).reject = true := by
    apply (a.refused u δ _ _).mpr
    intro y hy
    have low := high _ (read y (a.near _ _ hp hy))
    rwa [paint,dite_eq_left q.hit] at low
  let cert : LowerTest K d.SlotOf := ⟨_,a,x,ix q.target,d.lift,d.alive nz,slot _ q.hit,
    rep.atom,rep.edges,rep.products,u,δ,hp,b,pass⟩
  refine ⟨⟨d,cert,rfl,?_,Y,eq,hu⟩,rfl⟩
  intro r hr
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp hr
  exact rep.rules _ (Finset.mem_toList.mp m)

/-- Every rejected bound is detected on one finite rational interval.
The threshold is fixed before the precision. -/
theorem increase (b : ℚ) (h : ¬q.pay b) : ∃ t : Card B T, t.a.value = b := by
  by_contra! none
  apply h
  have test := (batch q.d.X q.s q.e).both
    (((paid_coord q.s q.target).sub (.const (b:ℝ))).test)
  obtain ⟨v,pass,le⟩ := test.exact_table (by
    intro η hη
    by_contra! no
    obtain ⟨t,e⟩ := (q.issue hη).2 b (fun y hy => by
      have hm : η < paint q.s y q.target - (b:ℝ) := no y hy
      linarith)
    exact none t e)
  exact ⟨v,pass,sub_nonpos.mp le⟩

theorem exists_table (seed : B.Seed) : ∃ v, q.terms 0 v :=
  (batch q.d.X q.s q.e).exact_table (fun _ h => (q.issue h).1 seed)

end Request
end Certified.Kit.LocalSheet
