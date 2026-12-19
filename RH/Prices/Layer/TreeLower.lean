module
public import RH.Prices.Layer.TreeSums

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

variable {c : Trial K ι} {A : ℝ} [Nonempty ι]

theorem Plan.gain (ok : Plan c A r) (cert : Holds c) (R : Rows K (Sites ι r b))
    (pass : ∀ᶠ p in R.rows, Pass (c.outline r) (p ∘ Obj.map Sum.inl)) :
    ∃ (X : Type) (_ : Fintype X) (Q : Rows K X) (k : Sites ι r b → X),
      Preserves R.rows k Q.rows ∧
      ∀ᶠ p in Q.rows, let q := p ∘ Obj.map k
        (Cube.J ι r b:ℝ) * (q (Obj.map Sum.inl (pinTable K ι r)) + c.γ - 1) ≤
        q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  let ss := shifts ι (Cube.L r b)
  have steps := (schedule (ι := ι) (L_pow r b)).1
  obtain ⟨X,_,Q,k,g,old,cl,geo⟩ := samples R c.T c
    (fun j => .inr (lowSlot r b j)) (fun i => .inl (far r i)) ss r b
  let a := k ∘ (Sum.inl : Boundary ι r → Sites ι r b)
  let f x := k (.inr (clip _ x))
  have eq : fill b a f = k := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change k (.inr (clip _ x.val)) = _
      rw [clip_val]
  have sum := smooth_sum (l:=Cube.L r b) (n:=N r b) Q k f c.T
  have heat := at_scale Q cert (Nat.cast_nonneg (α:=ℝ) (N r b))
  have valid : ∀ᶠ p in Q.rows, Pass (c.outline r) (p ∘ Obj.map a) := pass_map old pass
  have nn := eventually_all.mpr fun x : Tile ι r b =>
    Q.laws.nonneg (Obj.map k ((device K ι r b).place x c.T))
  refine ⟨X,inferInstance,Q,k,old,?_⟩
  filter_upwards [valid,geo,sum,heat,ok.costs Q,cutAll.mp (close c (cutRows Q k)),
    cutAll.mp (FiniteStock.floor (cutRows Q k)),cutAll.mp (pin_cost (cutRows Q a)),nn]
    with p h sample total check price near low pins pos
  let q := p ∘ Obj.map k
  let u := p ∘ Obj.map a
  have bound : (Cube.J ι r b:ℝ)*u (pinTable K ι r) ≤ q (scaffold K ι r b).obj := by
    have id : q ∘ Obj.map Sum.inl = u := by
      funext x
      simp only [q,u,a,Function.comp_apply,Obj.map_map]
    change (Cube.J ι r b:ℝ)*(q ∘ Obj.map Sum.inl) (pinTable K ι r) ≤ _ at low
    rwa [id] at low
  have read : q ∘ Obj.map Sum.inl = u := by
    funext x
    simp only [q,u,a,Function.comp_apply,Obj.map_map]
  change (Cube.J ι r b:ℝ)*((q ∘ Obj.map Sum.inl) (pinTable K ι r)+c.γ-1) ≤
    q (scaffold K ι r b).obj+∑ x : Tile ι r b, q ((device K ι r b).place x c.T)
  rw [read]
  rcases le_total (q (scaffold K ι r b).obj) ((Cube.J ι r b:ℝ)*(u (pinTable K ι r)+c.γ))
    with cheap|expensive
  · obtain ⟨m,Z,_,rem⟩ := sample
    let := m.space
    have net := in_net (c:=c) h (show distTable p = dist by rfl)
    have dx : ∀ x ∈ box ι (N r b), dist (f x) (a (mark r b x)) ≤ r.h^2*c.allowance := by
      intro x hx
      have v : Pass (c.outline r) (q ∘ Obj.map Sum.inl) := read.symm ▸ h
      have can := near v (by change q _ ≤ _; rw [read,← pins];exact cheap)
        (⟨x,hx⟩ : Hidden ι r b)
      rw [read_map] at can
      change distTable p (k (.inr (clip _ x))) (k (.inl (mark r b x))) ≤ _
      rw [show clip (N r b) x = (⟨x,hx⟩ : Hidden ι r b) from clip_val (⟨x,hx⟩ : Hidden ι r b)]
      exact can
    have adjust : ∃ U : SlabSamples f (a ∘ far r) ss (Frame.time r b) (MidCost p k c.T),
        Remote p c r b (a ∘ far r) U.y := by
      have e : (fun x => k (.inr (lowSlot r b (slot (width r b) x)))) = f :=
        funext fun x => by simp only [lowSlot_slot];rfl
      rw [← e]
      exact ⟨Z,rem⟩
    obtain ⟨Z,rem⟩ := adjust
    obtain ⟨D,hm,hF,_,hy,smooth⟩ := net.slab_lower c.allowance_nonneg dx steps Z
    have lo := ok.average D check price (by rw [hF,hy];exact rem) rfl h hF
    let cost x := p (Obj.map (stencil D.g x) c.T)
    have tile : (Cube.J ι r b:ℝ)*(c.γ-5/8) ≤
        ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
      calc
        _ ≤ (Cube.J ι r b:ℝ)*((1-r.h)^Fintype.card ι *
            ((N r b:ℝ)*𝔼 x ∈ grid ι D.m, cost x)) :=
          mul_le_mul_of_nonneg_left (ok.floor.trans
            (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
        _ = ∑ x ∈ grid ι D.m, cost x := by
          rw [← card_mul_expect, hm, Stock.core_real]
          ring
        _ ≤ ∑ x ∈ grid ι (N r b), p (Obj.map (stencil f x) c.T) :=
          total m D.g smooth D.m (by rw [hm,core_L])
        _ = _ := by
          rw [← sum_attach]
          refine sum_congr rfl fun x _ => ?_
          rw [← tile_fill (b:=b) p a f x c.T,eq]
          rfl
    refine le_trans ?_ (add_le_add bound tile)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun x _ => pos x)
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)

end FiniteStock
