module
public import RH.Prices.Fractions.PairedRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx FiniteRoutes
variable {A : Rows K I} {o z a b : I} {x : Bool → I} {p : Bool → I} {q : I} {t M ε : ℝ}

def FourBounds (d e : Distance I) (a b o z : I) (δ : ℝ) :=
  d z o ≤ e z o + δ ∧ d a b ≤ e a b + δ ∧
  e z a ≤ d z a + δ ∧ e z b ≤ d z b + δ

variable {d e f : Distance I} {δ : ℝ}

lemma fourKeep (K : Type) [Field K] (d : Distance I) (a b o z : I) (δ : ℝ) :
    Retained K (fun e => FourBounds d e a b o z δ) :=
  Retained.both (Retained.le (fun _ => d z o) (fun e => e z o+δ))
    (Retained.both (Retained.le (fun _ => d a b) (fun e => e a b+δ))
      (Retained.both (Retained.le (fun e => e z a) (fun _ => d z a+δ))
        (Retained.le (fun e => e z b) (fun _ => d z b+δ))))

lemma FourBounds.step (h : FourBounds d e a b o z δ)
    (m : IsPseudo e) (n : IsPseudo f) (c : Contracts e f o)
    (line : Between e a b o t) : FourBounds d f a b o z δ := by
  have fixed := c.line a b (by rw [m.comm o a,line.1,line.2];ring)
  unfold FourBounds
  rw [fixed,n.comm z o,c.radii,m.comm o z]
  exact ⟨h.1,h.2.1,(c.down z a).trans h.2.2.1,(c.down z b).trans h.2.2.2⟩

lemma sqShift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ux : x ≤ M) (uy : y ≤ M)
    (pos : 0 ≤ δ) (le : x ≤ y+δ) : x^2 ≤ y^2+δ*(2*M) := by
  have h := mul_le_mul (show x-y ≤ δ by linarith only [le])
    (show x+y ≤ 2*M by linarith only [ux,uy]) (add_nonneg hx hy) pos
  linarith only [h]

lemma FourBounds.compare (h : FourBounds d e a b o z δ)
    (m : IsPseudo d) (n : IsPseudo e)
    (md : ∀ i j, d i j ≤ M) (me : ∀ i j, e i j ≤ M)
    (ht : t ∈ Set.Icc 0 1) (pos : 0 ≤ δ)
    (fee : 3*(δ*(2*M)) ≤ ε/2) (test : sqBound e a b o z t (ε/2)) :
    sqBound d a b o z t ε := by
  have low (i j) := Rows.dNonneg m i j
  have high (i j) := Rows.dNonneg n i j
  have r := sqShift (low z o) (high z o) (md _ _) (me _ _) pos h.1
  have s := sqShift (low a b) (high a b) (md _ _) (me _ _) pos h.2.1
  have p := sqShift (high z a) (low z a) (me _ _) (md _ _) pos h.2.2.1
  have q := sqShift (high z b) (low z b) (me _ _) (md _ _) pos h.2.2.2
  have nonneg : 0 ≤ M := (low z o).trans (md z o)
  have g := sub_nonneg.mpr ht.2
  have t1 := (mul_le_of_le_one_right ht.1 (sub_le_self 1 ht.1)).trans ht.2
  have u := mul_le_of_le_one_left (show 0 ≤ δ*(2*M) by positivity) t1
  unfold sqBound at *
  linarith only [fee,u,test,r,mul_le_mul_of_nonneg_left p g,mul_le_mul_of_nonneg_left q ht.1,
    mul_le_mul_of_nonneg_left s (mul_nonneg ht.1 g)]

end InsertRows
