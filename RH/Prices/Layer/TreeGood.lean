module
public import RH.Prices.Layer.TreeBounds
public import RH.Prices.Layer.TreeWidths

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

variable {S : Type} {c : Trial K ι} {A : ℝ} [Nonempty ι]

set_option maxHeartbeats 700000 in
theorem Plan.assemble (ok : Plan c A r) (cert : Holds c) (b) [Finite S]
    (slots : S → ι) (H : ℝ) (hh : (∑ i ∈ (Set.finite_range slots).toFinset, dist (c.v i) 0) + 1/8 ≤ H)
    (small : (Fintype.card ι:ℝ) * tol c.v c.allowance r.h ≤ 1/16)
    (T : Obj K S) (L : Finset (Obj K S × ℝ))
    (same : c.T = Obj.map slots T)
    (paid : ∀ x ∈ L, ∃ y ∈ c.Q, y.1 = Obj.map slots x.1 ∧ y.2+H ≤ x.2) :
    Good (c.outline r) c.γ T L ((device K ι r b).retag slots) where
  binary := factors ..
  floor q := FiniteStock.floor q
  lower q cl pass := by
    have h := ok.guarantee cert q cl pass
    filter_upwards [h] with p low
    rw [same] at low
    exact low.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl (fun x _ =>
      congrArg p ((device K ι r b).move_eq slots x T))))
  upper := by
    intro B' _ f R _ u
    change Boundary ι r → B' at f
    let ss := shifts ι b.n
    have steps := (schedule (ι:=ι) b.pow).1
    obtain ⟨X,_,Q,k,g,old,cl,geo⟩ := samples R (scaffold K ι r b).obj c
      (fun j => f (highSlot r b j)) (f ∘ far r) ss r b
    let a := k ∘ f
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => g x.val)
    have pass : ∀ᶠ p in Q.rows, Pass (c.outline r) (p ∘ Obj.map a) := pass_map old u
    have fk : F ∘ Sum.inl = k := rfl
    refine ⟨cutRows Q F,pull_settled cl F,pull_kept old fk,?_⟩
    apply cutAll.mpr
    filter_upwards [pass,geo,ok.costs Q,smooth_expense Q k f b,
      tile_width (c:=c) Q r b small slots] with p h sample cost fee widths
    obtain ⟨m,Z,hg,rem⟩ := sample
    let := m.space
    have net := in_net (c:=c) h (show distTable p = dist by rfl)
    have changeZ : ∃ U : SlabSamples (a ∘ mark r b) (a ∘ far r) ss (Frame.time r b)
        (MidCost p k (scaffold K ι r b).obj), U.g = g ∧ Remote p c r b (a ∘ far r) U.y := by
      have eq : (fun x => k (f (highSlot r b (slot (width r b) x)))) = a ∘ mark r b :=
        funext fun x => by simp only [highSlot_slot]; rfl
      rw [← eq]
      exact ⟨Z,hg,rem⟩
    obtain ⟨U,ug,paid'⟩ := changeZ
    obtain ⟨D,hm,hF,hD,hy,smooth⟩ := net.slab_upper b c.allowance_nonneg steps U
    have dk := hD.trans ug
    let err (x : ι → ℕ) := 1/16 + (∑ i, D.loss x i) * A
    obtain ⟨avg,good⟩ := ok.upper_by_motion D cost (by rw [hF,hy];exact paid') rfl h hF
    have eq : (p ∘ Obj.map F) ∘ Obj.map (Sum.map f id) = p ∘ Obj.map (fill b a D.g) := by
      have ident : F ∘ (Sum.map f id) = fill b a D.g := by
        rw [dk]
        funext i
        cases i <;> rfl
      funext i
      simp only [Function.comp_apply,Obj.map_map,ident]
    dsimp only
    rw [eq]
    refine ⟨?_,fun x : Tile ι r b => err x.val,?_,?_⟩
    · change p (Obj.map (fill b a D.g) (scaffold K ι r b).obj) ≤
        (Cube.J ι r b:ℝ)*p (Obj.map F (Obj.map (Sum.inl ∘ f) (pinTable K ι r)))
      rw [Obj.map_map]
      exact fee m D.g smooth
    · refine (sum_attach (grid ι (N r b)) err).le.trans ?_
      change _ ≤ (N r b : ℝ) * (Cube.J ι r b:ℝ)
      rw [← Stock.tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (by linarith only [avg])
    · intro x W hw
      obtain ⟨y,mem,eq',price⟩ := paid W hw
      rw [← Device.move_eq,← eq']
      have hw' := (widths m D x.val (by rw [hm];exact x.property)).trans hh
      let := Fintype.ofFinite S
      rw [Function.comp_apply,tile_fill (b:=b) p a D.g x y.1,label_map]
      change (N r b:ℝ)*(p (Obj.map (stencil D.g x.val) y.1)+label p (stencil D.g x.val ∘ slots))
        ≤ W.2 + err x.val
      rw [mul_add]
      refine (add_le_add (good x.val y mem) hw').trans ?_
      rw [add_right_comm]
      exact add_le_add price le_rfl

end FiniteStock
