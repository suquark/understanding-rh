module
public import RH.Prices.Fractions.RowStep

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable {A : Rows K I} {d : Distance I}

lemma startPanel {h j : ℝ} (hh : 0 ≤ h) (hj : 0 ≤ j)
    (m : IsPseudo d) {x y p q : I}
    (hp : position d x y p 0 h) (hq : position d x y q j h) :
    d p q ≤ stride 0 j*(h*d x y) := by
  have r : j ≤ stride 0 j := by
    apply le_of_sq_le_sq _ (by unfold stride; positivity)
    linarith only [stride_sq (le_refl 0) hj,hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (mul_nonneg hh (Rows.dNonneg m x y)))
  linarith only [m.triangle p y q,m.comm y q,hp.2,hq.2]

/-- Both counts decrease along the two paths. At each step the only
prescribed lengths are linear multiples of the current endpoint distance. -/
theorem stairs [Fintype I] (i j : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (s : Sharp A) (x y p q : I)
    (hp : A.sees (fun d => position d x y p i h))
    (hq : A.sees (fun d => position d x y q j h)) :
    A.sees (fun d => d p q ≤ stride i j*(h*d x y)) := by
  induction i generalizing I j with
  | zero =>
    rw [Nat.cast_zero] at *
    filter_upwards [hp,hq,A.meaning] with z a b m
    exact startPanel hh (Nat.cast_nonneg _) m a b
  | succ i ih =>
    induction j generalizing I with
    | zero =>
      rw [Nat.cast_zero] at *
      filter_upwards [hp,hq,A.meaning] with z a b m
      have t := startPanel hh (Nat.cast_nonneg _) m b a
      rw [m.comm q p] at t
      simpa only [stride,zero_sub,sub_zero,neg_sq,zero_add,add_zero] using t
    | succ j ih' =>
      rw [Nat.cast_succ] at hp hq
      simp only [Nat.cast_succ]
      let f : I → I ⊕ Bool := Sum.inl
      let m : Bool → I ⊕ Bool := Sum.inr
      let a (b : Bool) := if b then q else p
      let t (b : Bool) : ℝ := 1 / (((if b then j else i : ℕ):ℝ)+1)
      have ht (b : Bool) : t b ∈ Set.Icc (0:ℝ) 1 := by
        unfold t
        exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
      have : Nonempty I := ⟨x⟩
      apply s.force f (fun d => d p q)
        (fun d => stride ((i:ℝ)+1) ((j:ℝ)+1)*(h*d x y))
      intro B sub
      obtain ⟨C,sharpC,bc,move⟩ := B.insertList a (fun _ => y) t ht
      have P := position_keep (x:=x) (y:=y) (p:=p) (i:=(i:ℝ)+1) (h:=h) bc
        (hp.filter_mono sub)
      have Q := position_keep (x:=x) (y:=y) (p:=q) (i:=(j:ℝ)+1) (h:=h) bc
        (hq.filter_mono sub)
      have left : C.sees (fun d => d (f p) (m false) ≤ h*d (f x) (f y) ∧
          d (f x) (f p) + d (f y) (m false) ≤ d (f x) (f y)-h*d (f x) (f y) ∧
          position d (f x) (f y) (m false) i h) := by
        filter_upwards [P,move,C.meaning] with z b w n
        exact next (i:=i) n b (w false)
      have right : C.sees (fun d => d (f q) (m true) ≤ h*d (f x) (f y) ∧
          d (f x) (f q) + d (f y) (m true) ≤ d (f x) (f y)-h*d (f x) (f y) ∧
          position d (f x) (f y) (m true) j h) := by
        filter_upwards [Q,move,C.meaning] with z b w n
        exact next (i:=j) n b (w true)
      have l := ih (j+1) sharpC (f x) (f y) (m false) (f q)
        (left.mono fun _ v => v.2.2) (by rw [Nat.cast_succ];exact Q)
      have r := ih' sharpC (f x) (f y) (f p) (m true)
        (by rw [Nat.cast_succ]; exact P) (right.mono fun _ v => v.2.2)
      rw [Nat.cast_succ] at l r
      refine ⟨C,bc,turn_row (i:=i) (j:=j) sharpC (Nat.cast_nonneg _) (Nat.cast_nonneg _) hh (f x) (f y) (f p) (f q)
        (m false) (m true) ?_⟩
      filter_upwards [left,right,l,r] with z a b c e
      exact ⟨a.2.1,b.2.1,a.1,b.1,c,e⟩

end InsertRows
