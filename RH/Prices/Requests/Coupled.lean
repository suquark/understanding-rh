module
public import RH.Prices.Requests.WireMoney

/-! Affine inequalities involving a finite number of rows at a time. -/
@[expose] public noncomputable section
open Function Filter Topology
open scoped Classical
namespace Certified.Kit.LocalSheet.Pose
variable {Ω : Type*} {I J : Type} {d : I → I → ℝ} {a b x : I} {t : ℝ}
  {F : Filter Ω}

abbrev Cost (Ω : Type*) (I J : Type) := (J → I) → Ω → ℝ
def Between (d : I → I → ℝ) (a b z : I) (t : ℝ) :=
  d a z = t*d a b ∧ d z b = (1-t)*d a b

def Pull (F : Filter Ω) (d : I → I → ℝ) (i : J) (a b : I) (c : ℝ)
    (f g : Cost Ω I J) :=
  ∀ z t, t ∈ Set.Icc (0:ℝ) 1 → Between d a b (z i) t →
    ∀ᶠ w in F, g z w ≤ f z w ∧ g z w ≤ f (update z i b) w + (1-t)*c

def Paired (F : Filter Ω) (d : I → I → ℝ) (H : Cost Ω I J → Prop) (i : J)
    (a b : I) (z : J → I) (δ : ℝ) :=
  ∀ h, H h → ∀ A B : ℝ → Ω → ℝ,
    (∀ c g, H g → Pull F d i a b c h g → ∀ᶠ w in F, g z w ≤ A c w) →
    (∀ c g, H g → Pull F d i b a (-c) h g → ∀ᶠ w in F, g z w ≤ B c w) →
    ∀ U : Ω → ℝ, (∀ c, ∀ᶠ w in F, h z w ≤ A c w + δ → h z w ≤ B c w + δ →
      h z w ≤ U w) → ∀ᶠ w in F, h z w ≤ U w

def Prepared (F : Filter Ω) (d : I → I → ℝ) (R : Cost Ω I J → Prop) :=
  ∀ ⦃f⦄, R f → ∀ i a b z, ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    ∃ H, H f ∧ (∀ h, H h → R h) ∧ Paired F d H i a b z (C/n)

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1-t) := by
  unfold Between
  rw [dsymm b x,dsymm x a,dsymm b a,sub_sub_cancel]
  exact ⟨h.2,h.1⟩

variable {R : Cost Ω I J → Prop} {f g : Cost Ω I J} {i : J} {z : J → I}
variable (pr : Prepared F d R) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include pr dsymm in
lemma single (hf : R f) (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : Between d a b (z i) t)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in F, f z w ≤ (1-t) * f (update z i a) w + t * f (update z i b) w + ε := by
  obtain ⟨C,run⟩ := pr hf i a b z
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/ε))
  have hn' : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).1
  have cut : C/(n:ℝ) ≤ ε :=
    ((div_lt_iff₀ (by positivity : (0:ℝ) < n)).mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ pos).mp (max_lt_iff.mp hn).2)).le
  obtain ⟨H,mem,_,step⟩ := run n hn'
  have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine step f mem (fun c w => f (update z i b) w + (1-t)*c)
    (fun c w => f (update z i a) w + t*(-c))
    (fun _ _ _ h => (h z t ht hz).mono fun _ u => u.2) ?_ _ ?_
  · intro c g _ h
    filter_upwards [h z _ ht' (hz.swap dsymm)] with w u
    simpa only [sub_sub_cancel] using u.2
  intro c
  exact Eventually.of_forall fun w h k => by
    linarith only [cut,mul_le_mul_of_nonneg_left h ht.1,mul_le_mul_of_nonneg_left k ht'.1]

include dself in
lemma Pull.start {c : ℝ} (h : Pull F d i a b c f g) (hz : z i = a) :
    ∀ᶠ w in F, g z w ≤ f z w ∧ g z w ≤ f (update z i b) w + c := by
  simpa only [sub_zero, one_mul] using
    h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])

include dself in
lemma Pull.stop {c : ℝ} (h : Pull F d i a b c f g) (hz : z i = b) :
    ∀ᶠ w in F, g z w ≤ f z w :=
  (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])).mono fun _ k => k.1

include dself in
lemma blend {H : Cost Ω I J → Prop} {p q : J → I} {δ η : ℝ} (m : ℕ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (step : Paired F d H i (p i) (q i) z δ)
    (box : ∀ h, H h → ∀ᶠ w in F, h z w ≤ (1-t)^2*h p w + t^2*h q w +
        (1-t)*t*(h (update q i (p i)) w+h (update p i (q i)) w) + η) :
    ∀ h, H h → ∀ᶠ w in F, h z w ≤ (1-t)*h p w + t*h q w + m*δ +
      ((1-t)*t*(1/2:ℝ)^m) * (h (update q i (p i)) w+h (update p i (q i)) w-
      (h p w+h q w)) + η := by
  let x := update q i (p i)
  let y := update p i (q i)
  induction m with
  | zero =>
    intro h hh
    filter_upwards [box h hh] with w b
    rw [Nat.cast_zero,pow_zero]
    linarith only [b]
  | succ m ih =>
    intro h hh
    have ex : x i = p i := update_self ..
    have ey : y i = q i := update_self ..
    let α := (1-t)*t*(1/2:ℝ)^m
    have h0 := ht.1
    have h1 := sub_nonneg.mpr ht.2
    have hα : 0 ≤ α := by unfold α; positivity
    have small : α ≤ (1-t)*t := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    have ha : 0 ≤ 1-t-α := by nlinarith [ht.1,ht.2]
    have hb : 0 ≤ t-α := by nlinarith [ht.1,ht.2]
    let base w := (1-t-α)*h p w + (t-α)*h q w + m*δ + η
    refine step h hh (fun c w => base w + α*(h q w+c+h y w))
      (fun c w => base w + α*(h x w+(h p w-c))) ?_ ?_ _ ?_
    · intro c g hg pull
      filter_upwards [Pull.start dself pull ex,Pull.start dself pull (z:=p) rfl,
        Pull.stop dself pull (z:=q) rfl,Pull.stop dself pull ey,ih g hg] with w u l r d₀ prior
      have h₁ := u.2
      rw [show update x i (q i) = q by unfold x;rw [update_idem,update_eq_self]] at h₁
      unfold base
      change g z w ≤ (1-t)*g p w + t*g q w + m*δ + α*(g x w+g y w-(g p w+g q w)) + η at prior
      linarith only [prior,mul_le_mul_of_nonneg_left l.1 ha,
        mul_le_mul_of_nonneg_left r hb,mul_le_mul_of_nonneg_left (add_le_add h₁ d₀) hα]
    · intro c g hg pull
      filter_upwards [Pull.start dself pull ey,Pull.stop dself pull (z:=p) rfl,
        Pull.start dself pull (z:=q) rfl,Pull.stop dself pull ex,ih g hg] with w u l r d₀ prior
      have h₂ := u.2
      rw [show update y i (p i) = p by unfold y;rw [update_idem,update_eq_self]] at h₂
      unfold base
      change g z w ≤ (1-t)*g p w + t*g q w + m*δ + α*(g x w+g y w-(g p w+g q w)) + η at prior
      linarith only [prior,mul_le_mul_of_nonneg_left l ha,
        mul_le_mul_of_nonneg_left r.1 hb,mul_le_mul_of_nonneg_left (add_le_add d₀ h₂) hα]
    intro c
    refine Eventually.of_forall fun w h₁ h₂ => ?_
    simp only [base,α,x,y] at h₁ h₂
    rw [pow_succ,Nat.cast_succ]
    linarith only [h₁,h₂]

include pr dself dsymm in
/-- Every ε needs only finitely many couplings. The answers on different
lists are allowed to change all their readings. -/
theorem Prepared.joint
    (bounded : ∀ f, R f → ∀ z, ∃ M, ∀ᶠ w in F, |f z w| ≤ M)
    (s : Finset J) (ht : t ∈ Set.Icc (0:ℝ) 1) {p q z : J → I}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i) (hf : R f)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ w in F, f z w ≤ (1-t)*f p w + t*f q w + ε := by
  induction s using Finset.induction_on generalizing p q z f ε with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp,hq]
    exact Eventually.of_forall fun _ => by linarith
  | @insert i s _ ih =>
    have ht' := sub_nonneg.mpr ht.2
    have ht₀ := ht.1
    let x := update q i (p i)
    let y := update p i (q i)
    have box (h : Cost Ω I J) (hh : R h) :
        ∀ᶠ w in F, h z w ≤ (1-t)^2*h p w+t^2*h q w+(1-t)*t*(h x w+h y w) + ε/2 := by
      have rest (a : I) : ∀ᶠ w in F, h (update z i a) w ≤
          (1-t)*h (update p i a) w+t*h (update q i a) w + ε/4 := by
        refine ih ?_ ?_ hh (by positivity)
        · intro j
          by_cases hj : j = i
          · simp [Between,hj,dself]
          · simpa only [update_of_ne hj] using hz j
        · intro j hj
          by_cases e : j = i
          · simp [e]
          · simpa only [update_of_ne e] using hstatic j (by simp [e,hj])
      filter_upwards [rest (p i),rest (q i),
        single pr dsymm hh ht (hz i) (show 0 < ε/4 by positivity)] with w rp rq one
      rw [update_eq_self] at rp rq
      unfold x y
      linarith only [one,mul_le_mul_of_nonneg_left rp ht',
        mul_le_mul_of_nonneg_left rq ht.1]
    obtain ⟨A,A₀⟩ := bounded f hf x
    obtain ⟨B,B₀⟩ := bounded f hf y
    obtain ⟨U,U₀⟩ := bounded f hf p
    obtain ⟨V,V₀⟩ := bounded f hf q
    obtain ⟨C,run⟩ := pr hf i (p i) (q i) z
    let G := (1-t)*t*(A+B+U+V)
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul (C+G)
    obtain ⟨m,hm,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (lim.eventually (gt_mem_nhds (show (C+G)*0 < ε/2 by simpa using half_pos pos)))).exists
    obtain ⟨H,mem,sub,step⟩ := run (m*2^m) (by positivity)
    filter_upwards [A₀,B₀,U₀,V₀,
      blend dself (p:=p) (q:=q) m ht step (fun h hh => box h (sub h hh)) f mem]
      with w ha hb hu hv h
    rw [show (m:ℝ)*(C/((m*2^m:ℕ):ℝ)) = C*(1/2:ℝ)^m by
      push_cast; rw [one_div,inv_pow]; field_simp] at h
    have cut : f x w+f y w-(f p w + f q w) ≤ A+B+U+V := by
      linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hu,abs_le.mp hv]
    have e := mul_le_mul_of_nonneg_left cut
      (show 0 ≤ (1-t)*t*(1/2:ℝ)^m by positivity)
    change (C+G)*(1/2:ℝ)^m < ε/2 at small
    unfold G x y at *
    linarith only [e,small,h]

end Certified.Kit.LocalSheet.Pose
