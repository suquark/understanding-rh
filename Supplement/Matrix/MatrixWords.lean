module
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Coefficients.Sectors.Defs
public import RH.Prices.Places.Descent.VFold
public import RH.Prices.Places.Sampling.JSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A diagonal matrix is a two-site tensor. The required changes of labels
are performed separately at the two sites, including when they coincide. -/
@[expose] public noncomputable section
/- Use this scalar bound for the diagonal matrix after selecting one group of words. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Panel
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))

open Certified.RationalRead.LocalBound.FiniteDemand

variable {Y : Type} [Finite Y]

lemma pure_bound {M : Layout Plane Y} {g : Y → K} (hg : M.Pure g)
    {c : ℝ} (h : ∀ y, g y ≠ 0 → Real.log (v (g y)) ≤ c) :
    ∀ᶠ u in G, read (r.val u) M g ≤ ↑c := by
  by_cases hh : g = 0
  · simp [hh]
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hh
  let := Fintype.ofFinite Y
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image _ (fun x => v (g x)) ⟨z,Finset.mem_univ z⟩
  have hpos : 0 < v (g y) := (v.pos hz).trans_le (hy z (Finset.mem_univ z))
  have ne := v.eq_zero.not.mp hpos.ne'
  let A := Layout.subsingle Plane Unit
  let w := (fun _ : Unit => g y)
  have hw : w ≠ 0 := Function.ne_iff.mpr ⟨(),ne⟩
  have bound : ∀ᶠ u in G, read (r.val u) M g ≤ read (r.val u) A w := by
    refine r.laws.contract (((M.pure_const (g y)⁻¹).mul hg).pull (A.local_snd M)) ?_ ?_
    · intro i
      simp only [map_mul,map_inv₀]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hy i.2 (Finset.mem_univ _))
    intro i
    simpa only [Fintype.sum_unique,w] using (mul_inv_cancel_left₀ ne (g i)).symm
  filter_upwards [bound,r.laws.scalar _ ne] with u hu eq
  rw [read_of A hw] at hu
  exact hu.trans (WithBot.coe_le_coe.mpr (eq.le.trans (h _ ne)))

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Family

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter Real Function
open scoped Classical
variable {K I : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (r : Family G v (id : Plane → Plane))

def diag (s : I → K) (xy : I × I) : K := if xy.1 = xy.2 then s xy.1 else 0

theorem live [Nonempty I] {s : I → K} (h : ∀ i, s i ≠ 0) : diag s ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Function.ne_iff.mpr ⟨(i,i),by simp [diag,h]⟩

variable [Finite I]

theorem read_diag (a b : Plane) (s : I → K) (h : ∀ i, s i ≠ 0) [Nonempty I] (u : Ω) :
    read (r.val u) (Layout.wire a b I) (diag s) =
      ↑(r.real (Layout.wire a b I) (diag s) u) := by
  rw [r.on_live _ _ (live h),read_of _ (live h)]

def bundle (N : ℕ) (p : (Fin N → I) × (Fin N → I)) : Fin N → I × I :=
  fun j => (p.1 j,p.2 j)

def unpack (N : ℕ) (p : Fin N → I × I) : (Fin N → I) × (Fin N → I) :=
  (fun j => (p j).1,fun j => (p j).2)

omit [Finite I] in
theorem powers (s : I → K) (N : ℕ) :
    tpow (diag s) N ∘ bundle N = diag (tpow s N) := by
  funext z
  rcases z with ⟨x,y⟩
  by_cases h : x = y
  · subst y
    simp [bundle,diag]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  simp only [comp_apply,tpow_apply,bundle,diag,h,ite_false]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem word_price [Nonempty I] (a b : Plane) (s : I → K)
    (h : ∀ i, s i ≠ 0) (N : ℕ) :
    ∀ᶠ u in G, read (r.val u) (Layout.wire a b (Fin N → I)) (diag (tpow s N)) =
      ↑((N:ℝ) * r.real (Layout.wire a b I) (diag s) u) := by
  let L := Layout.wire a b I
  let M := Layout.wire a b (Fin N → I)
  have down : M.Local (L.pow N) (bundle N) := fun _ _ _ e j =>
    ⟨fun z => congrFun (e.1 z) j,fun z => congrFun (e.2 z) j⟩
  have up : (L.pow N).Local M (unpack N) := fun _ _ _ e =>
    ⟨fun z => funext fun j => (e j).1 z,fun z => funext fun j => (e j).2 z⟩
  have back : diag (tpow s N) ∘ unpack N = tpow (diag s) N := by
    rw [←powers]
    rfl
  filter_upwards [r.laws.pull (tpow (diag s) N) down,
    r.laws.pull (diag (tpow s N)) up,r.power L (live h) N] with u lower upper fee
  rw [back] at upper
  rw [powers] at lower
  rw [r.on_id,r.on_id,r.on_live _ _ (tpow_ne_zero (live h) N)] at fee
  rw [lower.antisymm upper,read_of _ (tpow_ne_zero (live h) N),fee]

theorem multiply (a b : Plane) (s f : I → K) (C : ℝ)
    (bound : ∀ i, f i ≠ 0 → log (v (f i)) ≤ C) :
    ∀ᶠ u in G, read (r.val u) (Layout.wire a b I) (diag (fun i => s i * f i)) ≤
      read (r.val u) (Layout.wire a b I) (diag s) + ↑C := by
  let L := Layout.wire a b I
  let M := Layout.atom a I
  have small : M.Pure f := Layout.At.pure (s:=a) fun _ _ h => congrArg f (h rfl)
  have link : L.Local (L.prod M) (fun z => (z,z.1)) :=
    fun _ _ _ e => ⟨e,e.1⟩
  have eq : tmul (diag s) f ∘ (fun z => (z,z.1)) = diag (fun i => s i * f i) := by
    ext z
    simp [diag,ite_mul]
  filter_upwards [r.laws.pull (tmul (diag s) f) link,r.laws.tensor L M (diag s) f,
    r.pure_bound small bound] with u hp hm hc
  rw [eq,hm] at hp
  exact hp.trans (add_le_add_right hc _)

theorem flat [Nonempty I] (a b : Plane) (s : I → K)
    (h : ∀ i, s i ≠ 0) {C : ℝ} (rate : ∀ i, log (v (s i)) = C)
    (cal : r.Calibrated) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in G, |r.real (Layout.wire a b I) (diag s) u -
      (dist a b * log (Nat.card I) + C)| ≤ δ := by
  let ones : I → K := fun _ => 1
  have one : ∀ i, ones i ≠ 0 := fun _ => one_ne_zero
  have eq1 : (fun i => ones i * s i) = s := by funext i; exact one_mul _
  have eq2 : (fun i => s i * (s i)⁻¹) = ones := by funext i; exact mul_inv_cancel₀ (h i)
  have eq3 : wire I K = diag ones := rfl
  filter_upwards [multiply r a b ones s C (fun i _ => (rate i).le),
    multiply r a b s (fun i => (s i)⁻¹) (-C) (fun i _ => by rw [map_inv₀,log_inv,rate]),
    r.wired a b I hd] with u hi lo price
  rw [eq1,read_diag r a b s h,read_diag r a b ones one,←WithBot.coe_add,
    WithBot.coe_le_coe] at hi
  rw [eq2,read_diag r a b s h,read_diag r a b ones one,←WithBot.coe_add,
    WithBot.coe_le_coe] at lo
  rw [r.on_id,eq3,show r.length = fun _ => dist from cal] at price
  dsimp only [id_eq] at price
  rw [abs_le] at price ⊢
  constructor <;> linarith only [hi,lo,price.1,price.2]

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.MatrixWords
end
