module
public import RH.Digits.Recovery.Signals.LabelBook
public import RH.Coefficients.Sectors.Word

/-! Explicit indices for a sector of fixed degree. -/
@[expose] public section
open OAI.NumberTheory.ExtendedRiemannHypothesis Graded DigitLabels

namespace SectorSchema
variable {X I L : Type}

/-- Extend the partial function at each listed coordinate by a value in 0,...,d x. -/
def fill [DecidableEq X] (d : X →₀ ℕ) : List X → List (X → ℕ)
  | [] => [fun _ => 0]
  | x :: xs => (List.range (d x+1)).flatMap fun j =>
      (fill d xs).map fun f y => if y=x then j else f y

lemma fill_covers [DecidableEq X] (d e : X →₀ ℕ) (h : e ≤ d) (xs : List X) :
    ∃ f ∈ fill d xs, ∀ x ∈ xs, f x = e x := by
  induction xs with
  | nil => exact ⟨_,List.mem_singleton.mpr rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨(fun y => if y=x then e x else f y),List.mem_flatMap.mpr
      ⟨e x,List.mem_range.mpr (Nat.lt_succ_of_le (h x)),List.mem_map.mpr ⟨_,hf,rfl⟩⟩,?_⟩
    intro y hy
    dsimp only
    split
    · next eq => rw [eq]
    · next ne => exact he _ ((List.mem_cons.mp hy).resolve_left ne)

def encode (a : Labels X) (f : X → ℕ) : X →₀ ℕ :=
  letI := a.eq
  ⟨a.all.toFinset.filter (fun x => f x ≠ 0),f,fun x => by simp [a.cover x]⟩

def bounded (a : Labels X) (d : X →₀ ℕ) : List (X →₀ ℕ) :=
  letI := a.eq
  (fill d a.all).map (encode a)

lemma bounded_covers (a : Labels X) {d e : X →₀ ℕ} (h : e ≤ d) :
    e ∈ bounded a d := by
  let := a.eq
  obtain ⟨f,hf,he⟩ := fill_covers d e h a.all
  exact List.mem_map.mpr ⟨f,hf,Finsupp.ext (fun x => he x (a.cover x))⟩

def choices (r : List X) : (n : ℕ) → List (Fin n → X)
  | 0 => [Fin.elim0]
  | n+1 => r.flatMap fun a => (choices r n).map fun f => Fin.cons a f

lemma choices_cover (r : List X) {n : ℕ} (f : Fin n → X) (h : ∀ i, f i ∈ r) :
    f ∈ choices r n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨_,h 0,List.mem_map.mpr
      ⟨_,ih (fun i => f i.succ) (fun i => h i.succ),?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

variable (r : Labels X) (b : Labels I) {n : ℕ} (d : Deg X I)

def accepts (f : Fin n → Deg X I) : Prop :=
  (∀ x ∈ r.all, ∑ j, (f j).1 x = d.1 x) ∧
  (∀ y ∈ b.all, ∑ j, (f j).2 y = d.2 y)

instance accepts_dec (f : Fin n → Deg X I) : Decidable (accepts r b d f) := by
  unfold accepts
  infer_instance

theorem accepts_iff (f : Fin n → Deg X I) : accepts r b d f ↔ ∑ j, f j = d := by
  constructor
  · rintro ⟨h,k⟩
    exact Prod.ext (Finsupp.ext fun x => by
      rw [Prod.fst_sum,Finsupp.finsetSum_apply]; exact h x (r.cover x))
      (Finsupp.ext fun y => by
        rw [Prod.snd_sum,Finsupp.finsetSum_apply]; exact k y (b.cover y))
  · rintro rfl
    simp only [accepts,Prod.fst_sum,Prod.snd_sum,Finsupp.finsetSum_apply,
      implies_true,and_self]

def make (f : Fin n → Deg X I) : Option (Word n d) :=
  if h : accepts r b d f then some ⟨f,(accepts_iff r b d f).mp h⟩ else none

def axisEq (a : Labels X) : DecidableEq (X →₀ ℕ) :=
  fun v w => decidable_of_iff (∀ x ∈ a.all, v x = w x)
    ⟨fun h => Finsupp.ext (fun x => h x (a.cover _)), fun h x _ => congrArg (fun t : X →₀ ℕ => t x) h⟩

def wordLabels (n : ℕ) : Labels (Word n d) where
  all := (choices ((bounded r d.1).product (bounded b d.2)) n).filterMap (make r b d)
  cover w := by
    refine List.mem_filterMap.mpr ⟨w.val,choices_cover _ _ (fun j => ?_),?_⟩
    · exact List.mem_product.mpr ⟨bounded_covers r (w.le j).1,bounded_covers b (w.le j).2⟩
    exact dite_eq_left ((accepts_iff r b d w.val).mpr w.sum_eq)
  eq := by
    letI := axisEq r
    letI := axisEq b
    exact fun v w => decidable_of_iff (v.val = w.val)
      ⟨fun h => Word.ext (congrFun h),fun h => congrArg Word.val h⟩

end SectorSchema
