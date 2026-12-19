module
public import RH.Bounds.Pullback.PullAppend
public import RH.Digits.Recovery.Signals.LabelClosing
public import RH.Digits.Labels.CenteredPrice

public import RH.Bounds.Lower.DemandBasic

/-! The two free residues and the exact integer difference.
The difference determines the remaining residue at the horizontal site.
The upper estimate pays for this site only once. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open DigitLabels
namespace ExactPrice.Pullback

open RationalOnly Certified.RationalRead.LocalBound.FiniteDemand
open Filter Real
lemma Reads.join {q r : List Request} {p : RawCode → ℝ} :
    Reads (q ++ r) p ↔ Reads q p ∧ Reads r p := by
  simp only [Reads,List.filterMap_append,List.forall_mem_append]

namespace Three
variable {X H : Type} [DecidableEq H]
variable (d : Data X) (a : Labels H) (N m : ℕ)
def coordA (x : X × H × H) := x.2.1
def coordB (x : X × H × H) := x.2.2
variable {A : Type} [DecidableEq A] (l : X × H × H → A)

def actions : List Request :=
  let g := d.labels.pair (a.pair a)
  let d₀ := pull d g Prod.fst
  let d₁ := join d₀ (Single.view (ReadFrame.shareQ N 1) g coordA)
  let d₂ := join d₁ (Single.view (ReadFrame.shareQ N 2) g coordB)
  move d g Prod.fst ++ (Single.attach d₀ (ReadFrame.shareQ N 1) m coordA ++
    (Single.attach d₁ (ReadFrame.shareQ N 2) m coordB ++ Single.attach d₂ ![1,0] m l))

noncomputable section

def value (H : Type) (N : ℕ) :=
  ∑ i : Fin 3, dist 0 (Survey.site (ReadFrame.shareQ N i)) * log (Nat.card H)

open PriceDescent.Window
variable {Ω : Type*} {G : Filter Ω} {D : Type} [Field D] (J : Ice G D)

theorem exact_fresh (H : Type) [Finite H] [AddCommGroup H] :
    let s := (ReadFrame.atDepth N).shares
    ∀ᶠ p in G, J.center (View.read ⊥ (id : H → H) s) p = value H N := by
  intro s
  let A (i : Fin 3) := View.copies (s i) (id : H → H)
  let f : Shares (Fin 3) (id : H → H) → Fin 3 → H := Shares.part
  let V := View.read ⊥ (id : H → H) s
  have he : ((View.pi A).comap f).center = V.center :=
    View.center_ext fun r hr p q => by simp [A,V,f,hr]
  have sur : Function.Surjective f := fun j => ⟨⟨_,j,rfl⟩,rfl⟩
  let : Nonempty (Shares (Fin 3) (id : H → H)) :=
    ⟨⟨0,fun _ => 0,by simp⟩⟩
  filter_upwards [J.center_congr f sur he,J.center_pi A,
    eventually_all.mpr (fun i => J.center_copies_width H (s i))] with p comp sum widths
  rw [comp,sum,value]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := widths i
  rw [Cell.width_hull] at e
  have q : s i = {Survey.site (ReadFrame.shareQ N i)} := by
    rw [show s i = _ from (ReadFrame.shareQ_exact N i).symm,Finset.image_singleton]
    rfl
  rw [q,Flat.Cap.width_pair] at e
  unfold A
  rw [q]
  exact e

variable [Finite H] [Nonempty H] [Finite X] [Nonempty X] {B : Type} [Finite B]
variable {K : Subfield ℂ} (w : ℚ ≃+* K) {V : View Plane X} (hd : Shows d.cols V)
variable (c : X × H × H → B) (agree : ∀ i j, l i = l j ↔ c i = c j)
include hd agree w a in
theorem sent (Z : Kit K) :
    ∀ᶠ p in trial Z, Direct.valueAt p (DigitLabels.sites V N c) ≤
      Direct.valueAt p V + value H N - log (Nat.card H) + log (Nat.card B) + 3/((m:ℝ)+1) := by
  filter_upwards [by_trial w Z (actions d a N m l)] with p h
  let g := d.labels.pair (a.pair a)
  let e₀ := pull d g Prod.fst
  let e₁ := join e₀ (Single.view (ReadFrame.shareQ N 1) g coordA)
  let e₂ := join e₁ (Single.view (ReadFrame.shareQ N 2) g coordB)
  let r₀ := V.comap (Prod.fst : X × H × H → X)
  let r₁ := r₀ ⊔ View.copy (Survey.site (ReadFrame.shareQ N 1)) coordA
  let r₂ := r₁ ⊔ View.copy (Survey.site (ReadFrame.shareQ N 2)) coordB
  have h₀ : Shows e₀.cols r₀ := hd.pull Prod.fst
  have h₁ : Shows e₁.cols r₁ := h₀.join (one g (ReadFrame.shareQ N 1) coordA)
  have h₂ : Shows e₂.cols r₂ := h₁.join (one g (ReadFrame.shareQ N 2) coordB)
  simp only [actions,Reads.join] at h
  obtain ⟨b,i,j,k⟩ := h
  have hbase := pull_value w hd g Prod.fst p b
  have hi := Single.bound_at e₀ (ReadFrame.shareQ N 1) m coordA w h₀ coordA (fun _ _ => .rfl) p i
  have hj := Single.bound_at e₁ (ReadFrame.shareQ N 2) m coordB w h₁ coordB (fun _ _ => .rfl) p j
  have hk := Single.bound_at e₂ ![1,0] m l w h₂ c agree p k
  have at_axis : Survey.site ![1,0] = axis := share_axis N
  have s₀ : Survey.site (ReadFrame.shareQ N 0) = axis := share_axis N
  rw [at_axis,dist_zero_left,norm_axis,one_mul] at hk
  change Direct.valueAt p (r₂ ⊔ View.copy axis c) ≤ _
  rw [value,Fin.sum_univ_three,s₀,dist_zero_left,norm_axis,one_mul,
    show (3:ℝ)/(m+1) = 3*(1/(m+1)) by ring]
  unfold r₂ r₁ r₀ at *
  linarith only [hbase,hi,hj,hk]

end
end Three

end ExactPrice.Pullback
end
