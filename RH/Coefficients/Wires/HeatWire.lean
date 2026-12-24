module
public import RH.Coefficients.Wires.FireGrid
public import RH.Coefficients.Sectors.Wire
public import RH.Coefficients.Sectors.HeatRows
public import RH.Coefficients.Bose.Products
import all RH.Coefficients.Sectors.Wire
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}

/-- Only two-site prices and an eventual bound for each displacement are used. -/
structure WireLengths (P : Family G v₀ (id : Plane → Plane)) (D : Ω → Plane → ℝ) : Prop where
  bound (v : Plane) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ u in G, 0 ≤ D u v ∧ D u v ≤ B
  price (x y : Plane) (J : Type) [Finite J] [Nonempty J] (δ : ℝ) : 0 < δ →
    ∀ᶠ u in G, |P.real (Layout.wire x y J) (wire J K) u - D u (x-y) * log (Nat.card J)| ≤ δ

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {L X I : Type} [Finite L] [Finite X] [Finite I]
  (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane))

variable (hnv : IsNonarchimedean v₀) (D : Ω → Plane → ℝ) (hw : P.WireLengths D)
open Panel
variable (a : Graded K L X I) (x : X) (i : I)
    [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)

include hnv hw hcoeff
private theorem heat_wire_length {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.sector n (diag x i k) ≠ 0 ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G,
      |P.see (a.sectorView n (diag x i k)) (a.sector n (diag x i k)) u -
        D u (a.tap i - a.row x) * log (Nat.card (Word n k))| ≤ δ := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    ext s u w
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  constructor
  · intro eq
    let y : Word n k := Classical.ofNonempty
    have h := congrFun (he.symm.trans eq) (F y)
    rw [View.push_injective _ inj] at h
    exact one_ne_zero h
  intro δ hd
  rw [he]
  filter_upwards [P.see_comap hnv _ F (1 : Word n k → K),
    P.see_two_money hnv (a.tap i) (a.row x) (Word n k),
    hw.price (a.tap i) (a.row x) (Word n k) δ hd] with u c v e
  rw [c,hv,v]
  exact e


theorem heat_value_rows {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    P.graded a = showRows G
      (fun _ : Unit => fun u => Word.wireValue (D u (a.tap i - a.row x)) b) := by
  let r (u : Ω) := D u (a.tap i - a.row x)
  obtain ⟨B, hB, hr⟩ := hw.bound (a.tap i - a.row x)
  have approx (n : ℕ) (hn : 0 < n) (k : ℕ) (h : a.sector n (diag x i k) ≠ 0)
      (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ u in G, |P.grade a ⟨⟨n,diag x i k⟩,hn,h⟩ u - Word.wireRate (r u) b n k| ≤ ε := by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    filter_upwards [(heat_wire_length P hnv D hw a x i hcoeff hn k).2 _ (mul_pos he hp)] with u hu
    simp only [PriceDescent.Window.Family.grade,Word.wireRate,
      hscore _ (show (diag x i k).1 x = (diag x i k).2 i by rw [diag_fst, diag_snd]),diag_fst]
    rw [←sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hu
  refine Word.wire_rows (A := P.grade a) hB hb hr ?_ ?_
  · rintro ⟨⟨n,d⟩,hn,hd⟩
    obtain ⟨z,hz⟩ := Function.ne_iff.mp hd
    obtain ⟨k,hk⟩ : ∃ k, diag x i k = d := ⟨_, (on_diag a x i hcoeff hz).2⟩
    subst d
    exact ⟨n, hn, k, approx n hn k hd⟩
  intro n hn k
  have hd := (heat_wire_length P hnv D hw a x i hcoeff hn k).1
  exact ⟨⟨⟨n,diag x i k⟩,hn,hd⟩, approx n hn k hd⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
