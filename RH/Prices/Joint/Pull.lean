module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Joint.Rates
public import RH.Prices.Joint.Cut
public import RH.Prices.Rules.Movement
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace Certified.Kit.LocalSheet.Dynamic
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : Ω → I → I → ℝ}

namespace Quotation
variable (r : Quotation G v rate)
variable {A Y R : Type} [Finite Y] [Finite R]

lemma wire_ne (K A : Type) [Field K] [Nonempty A] : wire A K ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty A›
  exact Function.ne_iff.mpr ⟨(i,i),by simp [wire]⟩

omit [Finite Y] in
lemma tmul_wire_ne (A : Type) [Nonempty A] {T : Y → K} (hn : T ≠ 0) :
    tmul T (wire A K) ≠ 0 := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
  obtain ⟨i⟩ := ‹Nonempty A›
  exact Function.ne_iff.mpr ⟨(y,i,i),by simpa [wire,tmul] using hy⟩

lemma via [Fintype A] [Nonempty A] (L : Layout I Y) (T : A × Y → K) (hn : T ≠ 0) (x z : I) :
    ∀ᶠ w in G, r.money ((atom z A).prod L) T w ≤
      r.money ((atom x A).prod L) T w + rate w x z * log (Nat.card A) + r.σ := by
  let M := (atom x A).prod L
  have u := r.via_table (L:=M.prod (Layout.wire x z A)) (M:=(atom z A).prod L)
    (atom x A) (tmul_wire_ne A hn) hn
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..)
    (by simp) (fun _ => by simp [wire])
  filter_upwards [u,r.product M (Layout.wire x z A) hn (wire_ne K A),r.wired x z A] with w a b c
  rw [b] at a
  linarith only [a,(abs_le.mp c).2]

lemma swap (L : Layout I Y) (a b : I) (V : Y × R × R → K) (w) :
    r.money (L.prod (Layout.wire a b R)) (flipWire V) w =
      r.money (L.prod (Layout.wire b a R)) V w := by
  let e : (Y × R × R) ≃ (Y × R × R) := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)
  have k : L.prod (Layout.wire a b R) = (L.prod (Layout.wire b a R)).comap e := by
    ext; exact ⟨fun h => ⟨h.1,h.2.2,h.2.1⟩,fun h => ⟨h.1,h.2.2,h.2.1⟩⟩
  rw [k,r.comap]
  rfl

lemma move_wire (L : Layout I Y) (V : Y × R × R → K) (hn : V ≠ 0) (a b x z : I) :
    ∀ᶠ w in G, r.money (L.prod (Layout.wire a b R)) V w ≤
      r.money (L.prod (Layout.wire x z R)) V w + (rate w a x + rate w z b) * log (Nat.card R) + 2*r.σ := by
  let := Fintype.ofFinite R
  have : Nonempty R := ⟨(Function.ne_iff.mp hn).choose.2.1⟩
  have h (x z b : I) (V : Y × R × R → K) (nv : V ≠ 0) :
      ∀ᶠ w in G, r.money (L.prod (Layout.wire x b R)) V w ≤
        r.money (L.prod (Layout.wire x z R)) V w + rate w z b * log (Nat.card R) + r.σ := by
    let e : (Y × R × R) ≃ R × (Y × R) := (Equiv.prodAssoc ..).symm.trans (Equiv.prodComm ..)
    have ha c : L.prod (Layout.wire x c R) =
        ((atom c R).prod (L.prod (atom x R))).comap e := by
      ext
      exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩,fun h => ⟨h.2.1,h.2.2,h.1⟩⟩
    simp only [ha,r.comap]
    exact r.via _ _ (fun eq => nv (by funext i; simpa using congrFun eq (e i))) _ _
  have nv : flipWire V ≠ 0 := by
    intro hv
    apply hn
    funext i
    exact congrFun hv (i.1,i.2.swap)
  filter_upwards [h b x a (flipWire V) nv,h x z b V hn,r.comm x a] with w h₁ h₂ symm
  rw [r.swap,r.swap,symm] at h₁
  linarith only [h₁,h₂]

variable [Fintype A] {T : A × Y → K} {U : (A × Y) × (R × R) → K}
lemma diagram (L : Layout I Y) (x z : I) (hn : T ≠ 0) (nu : U ≠ 0)
    {D : Type} [Fintype D] [Nonempty D] {f g : A → R → D → K}
    (hf : ∀ i s k, v (f i s k) ≤ 1) (hg : ∀ j t k, v (g j t k) ≤ 1)
    (h : ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)) :
    ∀ᶠ w in G, r.money (((atom x A).prod L).prod (Layout.wire x z R)) U w ≤
      r.money ((atom z A).prod L) T w + rate w x z * log (Nat.card D) + r.σ := by
  have ht := r.via_table (N := (atom z A).prod (Layout.wire x z D))
    (L := ((atom z A).prod L).prod (Layout.wire x z D))
    (M := ((atom x A).prod L).prod (Layout.wire x z R)) (tmul_wire_ne D hn) nu
    (f := fun q => ((q.2.1,q.1.1.2),q.2.2))
    (g := fun q => f q.1.1.1 q.1.2.1 q.2.2.1 * g q.2.1 q.1.2.2 q.2.2.2)
    (fun _ _ _ h => ⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
    (Layout.Pure.mul (Layout.At.pure (s := x) (by
        intro q q' e; dsimp only
        rw [e.1.1.1 rfl, e.1.2.1 rfl, e.2.2.1 rfl]))
      (Layout.At.pure (s := z) (by
        intro q q' e; dsimp only
        rw [e.2.1 rfl, e.1.2.2 rfl, e.2.2.2 rfl])))
    (by
      intro q
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..))
    (by
      rintro ⟨⟨i,y⟩,s,t⟩
      simp [h, Fintype.sum_prod_type,wire,Finset.mul_sum])
  filter_upwards [ht,r.product ((atom z A).prod L) (Layout.wire x z D) hn (wire_ne K D),
    r.wired x z D] with w u p q
  rw [p] at u
  linarith only [u,(abs_le.mp q).2]

lemma pull (L : Layout I Y) (hT : T ≠ 0) (hU : U ≠ 0)
    {a b x : I} {c t : ℝ}
    (hc : HasCut v T U 1 c) (ht : t ≤ 1) (hx : ∀ᶠ w in G, Pose.Between (rate w) a b x t) :
    ∀ᶠ w in G,
      let bill := r.money (((atom x A).prod L).prod (Layout.wire a b R)) U w
        - rate w a b * log (Nat.card R) - 3*r.σ
      bill ≤ r.money ((atom x A).prod L) T w ∧
        bill ≤ r.money ((atom b A).prod L) T w + (1-t) * c * rate w a b := by
  obtain ⟨D,_,_,f,g,hf,hg,hB,h⟩ := hc
  have key (z : I) :
      ∀ᶠ w in G, r.money (((atom x A).prod L).prod (Layout.wire a b R)) U w ≤
        r.money ((atom z A).prod L) T w + rate w x z * log (Nat.card D)
          + (rate w a x + rate w z b) * log (Nat.card R) + 3*r.σ := by
    filter_upwards [r.move_wire _ U hU a b x z,r.diagram L x z hT hU hf hg h] with w h₁ h₂
    linarith only [h₁,h₂]
  rw [one_mul] at hB
  filter_upwards [key x,key b,r.self x,r.self b,hx,r.nn a b] with w u v xx bb hx nn
  dsimp only
  rw [xx, hx.1, hx.2] at u
  rw [hx.1, hx.2, bb] at v
  constructor
  · linarith only [u]
  · have payment := mul_le_mul_of_nonneg_left hB (mul_nonneg (sub_nonneg.mpr ht) nn)
    linarith only [v,payment]

end Quotation
end Certified.Kit.LocalSheet.Dynamic
end
