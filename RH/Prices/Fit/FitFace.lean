module
public import RH.Prices.Sampling.FitLocal
public import RH.Prices.Places.Correction.WSub
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch Filter
open scoped Classical Pointwise
namespace ShortFit
variable {K S : Type} [Field K] {Ω : Type*}

open Topology
/-- For each of the finitely many real coordinates, restrict attention to
arbitrarily small neighbourhoods of a cluster value. No other coordinates
need to converge, and no countable exhaustion is used. -/
lemma finite_limits {X : Type*} (p : Ω → X → ℝ) (G : Filter Ω) [G.NeBot]
    (w : Finset X) (b : ∀ x ∈ w, ∃ c : ℝ, ∀ᶠ u in G, p u x ∈ Set.Icc 0 c) :
    ∃ H : Filter Ω, H.NeBot ∧ H ≤ G ∧
      ∀ x ∈ w, ∃ a, Tendsto (fun u => p u x) H (𝓝 a) := by
  induction w using Finset.induction with
  | empty => exact ⟨G,inferInstance,le_rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨H,live,h,l⟩ := ih (fun i hi => b i (Finset.mem_insert_of_mem hi))
    obtain ⟨c,e⟩ := b x (Finset.mem_insert_self ..)
    let f := fun u => p u x
    have lower : IsBoundedUnder (· ≥ ·) H f :=
      isBoundedUnder_of_eventually_ge ((e.filter_mono h).mono fun _ a => a.1)
    have upper : IsBoundedUnder (· ≤ ·) H f :=
      isBoundedUnder_of_eventually_le ((e.filter_mono h).mono fun _ a => a.2)
    have z : MapClusterPt (limsup f H) H f :=
      MapClusterPt.limsup lower.isCoboundedUnder_le upper
    refine ⟨comap f (𝓝 (limsup f H)) ⊓ H,neBot_inf_comap_iff_map'.mpr z,inf_le_right.trans h,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|m
    · exact ⟨_,tendsto_iff_comap.mpr inf_le_left⟩
    obtain ⟨a,r⟩ := l _ m
    exact ⟨a,r.mono_left inf_le_right⟩

/-- A family of finite answers. Only coordinates with an explicitly
verified common value may be read as real numbers. -/
structure Face (K S : Type) [Field K] where
  rows : Filter (Obj K S → ℝ)
  live : rows.NeBot
  ok : Sheet rows id

attribute [instance] Face.live
namespace Face
variable (f : Face K S) {x y : Obj K S}

def Knows (x : Obj K S) := ∃ a, ∀ᶠ p in f.rows, p x = a

def val (x : Obj K S) : ℝ :=
  if h : f.Knows x then h.choose else 0

lemma seen (h : f.Knows x) : ∀ᶠ p in f.rows, p x = f.val x := by
  rw [val,dite_eq_left h]
  exact h.choose_spec

lemma unique {a : ℝ} (h : ∀ᶠ p in f.rows, p x = a) : f.val x = a := by
  obtain ⟨_,l,r⟩ := ((f.seen (x:=x) ⟨a,h⟩).and h).exists
  exact l.symm.trans r

lemma fixed {a : ℝ} (h : ∀ᶠ p in f.rows, p x = a) : f.Knows x ∧ f.val x = a :=
  ⟨⟨_,h⟩,f.unique h⟩

lemma nonneg (x : Obj K S) : 0 ≤ f.val x := by
  by_cases h : f.Knows x
  · obtain ⟨_,u,e⟩ := ((f.ok.nonneg x).and (f.seen h)).exists
    rwa [← e]
  simp [val,h]

lemma zero : f.Knows 0 ∧ f.val 0 = 0 := f.fixed f.ok.zero
lemma one : f.Knows 1 ∧ f.val 1 = 0 := f.fixed f.ok.one

lemma res (hx : f.Knows x) (hy : f.Knows y) (r : x.Res y) : f.val y ≤ f.val x := by
  obtain ⟨p,a,b,c⟩ := ((f.seen hx).and ((f.seen hy).and (f.ok.res r))).exists
  rwa [← a,← b]

lemma mul (hx : f.Knows x) (hy : f.Knows y) (nx : x ≠ 0) (ny : y ≠ 0) :
    f.Knows (x*y) ∧ f.val (x*y) = f.val x + f.val y := by
  apply f.fixed
  filter_upwards [f.seen hx,f.seen hy,f.ok.mul nx ny] with p a b c
  exact c.trans (congrArg₂ (·+·) a b)

lemma pow (hx : f.Knows x) (n : ℕ) :
    f.Knows (x^n) ∧ f.val (x^n) = n * f.val x := by
  apply f.fixed
  filter_upwards [f.seen hx,f.ok.pow x n] with p a b
  exact b.trans (congrArg (fun z : ℝ => n*z) a)

lemma prod (hx : f.Knows x) (hy : f.Knows y) :
    f.Knows (x*y) ∧ f.val (x*y) ≤ f.val x + f.val y := by
  by_cases h : x*y = 0
  · rw [h,f.zero.2]
    exact ⟨f.zero.1,add_nonneg (f.nonneg _) (f.nonneg _)⟩
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  exact (f.mul hx hy a b).imp_right Eq.le

end Face
end ShortFit
end
