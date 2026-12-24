module
public import RH.Prices.WireGrid.Average.CubeFinal
import Mathlib.Tactic.Linarith

/-! For an abelian group of columns, simultaneous bisection removes
one binary digit of a shift. Use the opposite order on one pair of
endpoints for that shift, and the same order to preserve old identities. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
namespace FiniteStock.CubeMean

variable {K I Y G : Type} [Field K] [CommGroup G] [Fintype G]
  {A : Rows K I} {u : Y → G → I} {B : Rows K (Sites I Y G)}

def Tied (B : Rows K (Sites I Y G)) (s : G) : Prop :=
  ∀ y g, B.sees fun d => d (row y g) (row y (g*s)) ≤ 0

structure State (A : Rows K I) (u : Y → G → I) (B : Rows K (Sites I Y G)) : Prop where
  closed : Settled B.rows id
  old : Preserves A.rows Sum.inl B.rows
  avg : Average B u

variable [Fintype I] [Fintype Y]

lemma tied_one : Tied B 1 := fun y g => B.meaning.mono fun _ m => by
  simpa only [mul_one] using (m.self (row y g)).le

lemma Tied.mul {s t : G} (hs : Tied B s) (ht : Tied B t) : Tied B (s*t) := by
  intro y g
  filter_upwards [B.meaning,hs y g,ht y (g*s)] with p m h k
  rw [←mul_assoc]
  exact (m.triangle _ _ _).trans ((add_nonpos h k))

lemma Tied.pow {s : G} (hs : Tied B s) (n : ℕ) : Tied B (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact tied_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

lemma Tied.prod {E : Type} (s : E → G) (L : Finset E) (hs : ∀ e ∈ L, Tied B (s e)) :
    Tied B (∏ e ∈ L, s e) := by
  induction L using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact tied_one
  | insert e L he ih =>
    rw [Finset.prod_insert he]
    exact (hs e (Finset.mem_insert_self _ _)).mul (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

theorem start (A : Rows K I) (u : Y → G → I) : ∃ B, State A u B := by
  obtain ⟨C,cl,kept,up,_⟩ := extend A Sum.inl (origin u) (origin u) (fun _ => rfl)
    (fun _ => rfl) 0 (by norm_num)
  refine ⟨C,cl,kept,?_⟩
  intro V
  filter_upwards [eventually_all.mpr (fun g : G => up (Obj.map (shift g) V))] with p e
  refine Finset.sum_le_sum (fun g _ => ?_)
  simpa [Obj.map_map,Function.comp_assoc] using e g

theorem halve (z : State A u B) {s : G} (twice : Tied B (s*s)) :
    ∃ C, State A u C ∧ (∀ t, Tied B t → Tied C t) ∧ Tied C s := by
  obtain ⟨C,cl,incl,avg,pts⟩ := half_step z.avg s
  let k : Sites I Y G → Sites I Y G ⊕ (Y × G) := Sum.map Sum.inl id
  refine ⟨lift C k,⟨?_,through (compose z.old incl) rfl,avg⟩,?_⟩
  · intro r v
    have t := cl.linear (fun y => Line.var (Obj.map k y))
    exact eventually_map.mpr (t _ fun δ hd => eventually_map.mp (v δ hd))
  let a (y : Y) (g : G) : Sites I Y G ⊕ (Y × G) := .inl (row y g)
  let b (y : Y) (g : G) : Sites I Y G ⊕ (Y × G) := .inr (y,g)
  have point (y : Y) (g : G) : C.sees fun d => Between d (a y g) (a y (g*s)) (b y g) (1/2) :=
    pts.mono fun _ q => q y g
  have old {t} (h : Tied B t) (y : Y) (g : G) :
      C.sees fun d => d (a y g) (a y (g*t)) ≤ 0 :=
    (preserves_dist incl).le (fun d => d (row y g) (row y (g*t))) (fun _ => 0) (h y g)
  have sh := sharp_of_settled cl
  have half : (1/2:ℝ) ∈ Set.Icc 0 1 := by norm_num
  constructor
  · intro t h y g
    apply eventually_map.mpr
    filter_upwards [sh.joint half (point y g) (point y (g*t)), old h y g, old h y (g*s)]
      with p bound left right
    rw [mul_right_comm g t s] at bound
    rw [show distTable (fun x => p (Obj.map k x)) (row y g) (row y (g*t)) =
      distTable p (b y g) (b y (g*t)) from mapped p _ _]
    linarith only [bound,left,right]
  · intro y g
    have swap : C.sees fun d => Between d (a y (g*s)) (a y g) (b y g) (1/2) := by
      filter_upwards [point y g,C.meaning] with p v m
      obtain ⟨h,k'⟩ := v
      constructor
      · rw [m.comm,m.comm (a y (g*s))]; linarith only [k']
      · rw [m.comm,m.comm (a y (g*s))]; linarith only [h]
    apply eventually_map.mpr
    filter_upwards [sh.joint half swap (point y (g*s)), old twice y g,C.meaning]
      with p bound far m
    rw [m.self,mul_assoc g s s] at bound
    rw [show distTable (fun x => p (Obj.map k x)) (row y g) (row y (g*s)) =
      distTable p (b y g) (b y (g*s)) from mapped p _ _]
    linarith only [bound,far]

end FiniteStock.CubeMean
end
