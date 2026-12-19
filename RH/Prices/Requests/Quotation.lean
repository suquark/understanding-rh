module
public import RH.Prices.Requests.Coupled
public import RH.Prices.Joint.Cut
public import RH.Prices.Rules.Movement
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace Certified.Kit.LocalSheet
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Topology Real Function
open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Layout (atom)
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
  {v : AbsoluteValue K ℝ} {rate : I → I → ℝ}

/-- A row assigns a real cost to a layout with a nonzero tensor.
All inequalities for finitely many tensors must be available on the same row.
One wire of alphabet size n costs rate * log n up to σ. -/
structure Quotation (G : Filter Ω) (v : AbsoluteValue K ℝ) (rate : I → I → ℝ) where
  money : ∀ {Y : Type} [Finite Y], Layout I Y → (Y → K) → Ω → ℝ
  σ : ℝ
  loss : ℝ
  slack_nn : 0 ≤ σ
  loss_nn : 0 ≤ loss
  self : ∀ a, rate a a = 0
  comm : ∀ a b, rate a b = rate b a
  comap : ∀ {Y A : Type} [Finite Y] [Finite A] (L : Layout I A) (e : Y ≃ A) (T : Y → K) (w),
    money (L.comap e) T w = money L (T ∘ e.symm) w
  product : ∀ {Y R : Type} [Finite Y] [Finite R] (L : Layout I Y) (M : Layout I R)
    {T : Y → K} {U : R → K}, T ≠ 0 → U ≠ 0 → ∀ᶠ w in G,
    money (L.prod M) (tmul T U) w = money L T w + money M U w
  wired : ∀ (a b : I) (J : Type) [Finite J] [Nonempty J],
    ∀ᶠ w in G, |money (Layout.wire a b J) (wire J K) w - rate a b * log (Nat.card J)| ≤ σ
  power : ∀ {Y : Type} [Finite Y] (L : Layout I Y) {T : Y → K}, T ≠ 0 → ∀ n : ℕ,
    ∀ᶠ w in G, money (L.pow n) (tpow T n) w = n * money L T w
  bounded : ∀ {Y : Type} [Finite Y] (L : Layout I Y) {T : Y → K}, T ≠ 0 →
    ∃ c : ℝ, ∀ᶠ w in G, |money L T w| ≤ c
  via_table : ∀ {Y R A : Type} [Finite Y] [Finite R] [Fintype A]
    {L : Layout I Y} {M : Layout I R} (N : Layout I A) {T : Y → K} {U : R → K},
    T ≠ 0 → U ≠ 0 → ∀ (f : R × A → Y) (g : R × A → K),
      (M.prod N).Local L f → (M.prod N).Pure g → (∀ q, v (g q) ≤ 1) →
      (∀ i, U i = ∑ j, T (f (i,j)) * g (i,j)) →
      ∀ᶠ w in G, money M U w ≤ money L T w
  sum_hit : ∀ {Y : Type} [Finite Y] (L : Layout I Y) (t : Bool → Y → K),
    (∑ j, t j) ≠ 0 → ∀ᶠ w in G, ∃ j, t j ≠ 0 ∧
      money L (∑ j, t j) w ≤ money L (t j) w + loss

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
      r.money ((atom x A).prod L) T w + rate x z * log (Nat.card A) + r.σ := by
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
      r.money (L.prod (Layout.wire x z R)) V w + (rate a x + rate z b) * log (Nat.card R) + 2*r.σ := by
  let := Fintype.ofFinite R
  have : Nonempty R := ⟨(Function.ne_iff.mp hn).choose.2.1⟩
  have h (x z b : I) (V : Y × R × R → K) (nv : V ≠ 0) :
      ∀ᶠ w in G, r.money (L.prod (Layout.wire x b R)) V w ≤
        r.money (L.prod (Layout.wire x z R)) V w + rate z b * log (Nat.card R) + r.σ := by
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
  filter_upwards [h b x a (flipWire V) nv,h x z b V hn] with w h₁ h₂
  rw [r.swap,r.swap,r.comm x a] at h₁
  linarith only [h₁,h₂]

end Quotation
end Certified.Kit.LocalSheet
end
