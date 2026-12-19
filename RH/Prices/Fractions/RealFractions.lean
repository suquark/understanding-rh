module
public import RH.Prices.Fractions.SpreadRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype I] [Fintype J] [Nonempty J]

/-- Only the interpolation inequality is required. Setting one endpoint
to an old site gives both bounds on the lengths of the pieces. -/
theorem Rows.mix (A : Rows K I) (i : I → J) (a b : J → I)
    (ha : Function.LeftInverse a i) (hb : Function.LeftInverse b i)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K J, Sharp B ∧ Keeps A i B ∧ B.sees (fun d =>
      (∀ x, Between d (i (a x)) (i (b x)) x t) ∧
      ∀ x y, d x y ≤ (1-t)*d (i (a x)) (i (a y)) + t*d (i (b x)) (i (b y))) := by
  obtain ⟨M,mp,bound⟩ := A.diameter
  choose r rn up approx using fun n : ℕ => ratBelow ht.1
    (show 0 < 1/((n:ℝ)+1) by positivity)
  have mk (n : ℕ) : ∃ B : Rows K J, Keeps A i B ∧
      B.sees (fun d => ∀ x y, d x y ≤ M) ∧
      ∀ x y, B.sees (fun d => d x y ≤
        (1-t)*d (i (a x)) (i (a y)) + t*d (i (b x)) (i (b y)) + M*(1/((n:ℝ)+1))) := by
    have h : r n ∈ Set.Icc 0 1 := ⟨rn n,by exact_mod_cast (up n).trans ht.2⟩
    obtain ⟨G,liv,law,cap,_,old,_,all⟩ :=
      geometry i a b ha hb (r n) h A.laws A.cap
    let B : Rows K J := ⟨G,liv,law,cap⟩
    have keep : Keeps A i B := preserves_dist old
    have bd (x y) : B.sees (fun d => d (i x) (i y) ≤ M) :=
      keep.le (fun d => d x y) (fun _ => M) (bound.mono fun _ u => u x y)
    have lo : 0 ≤ (r n:ℝ) := by exact_mod_cast h.1
    have hi : 0 ≤ 1-(r n:ℝ) := sub_nonneg.mpr ((up n).trans ht.2)
    refine ⟨B,keep,eventually_all.mpr fun x => eventually_all.mpr fun y => ?_,fun x y => ?_⟩
    · filter_upwards [all,bd (a x) (a y),bd (b x) (b y)] with p m u v
      exact (m.2.2 x y).trans ((add_le_add (mul_le_mul_of_nonneg_left u hi)
        (mul_le_mul_of_nonneg_left v lo)).trans (by ring_nf; exact le_rfl))
    filter_upwards [all,bd (a x) (a y)] with p m u
    have v := Rows.dNonneg m.1 (i (b x)) (i (b y))
    have step : t - (r n:ℝ) ≤ 1/((n:ℝ)+1) := by linarith only [approx n]
    linarith only [m.2.2 x y,mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (up n)),
      mul_le_mul_of_nonneg_left step mp.le,mul_nonneg (sub_nonneg.mpr (up n)) v]
  choose B keep bd cost using mk
  obtain ⟨C,read⟩ := collect (s:=atTop) B (Eventually.of_forall bd)
  have cp : Keeps A i C := fun x y hx hy h =>
    (read _).mpr (Eventually.of_forall fun n => keep n _ _ hx hy h)
  obtain ⟨D,exactD,cd,recover⟩ := C.corrected
  have upper (x y) : D.sees (fun d =>
      d x y ≤ (1-t)*d (i (a x)) (i (a y)) + t*d (i (b x)) (i (b y))) := by
    refine recover (fun d => d x y)
      (fun d => (1-t)*d (i (a x)) (i (a y)) + t*d (i (b x)) (i (b y)))
      (by wire_linear) (by wire_linear) fun ε he => (read _).mpr ?_
    filter_upwards [smallerThan (div_pos he mp)] with n v
    have s : M*(1/((n:ℝ)+1)) ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ mp).mp v
    exact (cost n x y).mono fun _ u => u.trans (add_le_add le_rfl s)
  refine ⟨D,exactD,cp.trans cd,?_⟩
  filter_upwards [D.meaning,eventually_all.mpr fun x => eventually_all.mpr (upper x)] with p m u
  refine ⟨fun x => ?_,u⟩
  have l := u (i (a x)) x
  have r := u x (i (b x))
  rw [ha _,hb _,m.self,mul_zero,zero_add] at l
  rw [ha _,hb _,m.self,mul_zero,add_zero] at r
  constructor <;> linarith only [l,r,m.triangle (i (a x)) x (i (b x))]

end InsertRows
namespace InsertRows
variable {K I J : Type} [Field K] [Fintype I] [Fintype J] [Nonempty I]

theorem Rows.add (A : Rows K I) (a b : J → I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K (I ⊕ J), Sharp B ∧ Keeps A Sum.inl B ∧ B.sees (fun d =>
      (∀ j, Between d (.inl (a j)) (.inl (b j)) (.inr j) t) ∧
      ∀ j k, d (.inr j) (.inr k) ≤ (1-t)*d (.inl (a j)) (.inl (a k)) +
        t*d (.inl (b j)) (.inl (b k))) := by
  obtain ⟨B,h,r,m⟩ := A.mix Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  exact ⟨B,h,r,m.mono fun _ u => ⟨fun j => u.1 (.inr j),fun j k => u.2 (.inr j) (.inr k)⟩⟩

end InsertRows
