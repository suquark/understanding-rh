module
public import RH.Prices.Fractions.Plot

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

open CatLocal.Approx
variable {A : Rows K I} {B : Rows K J} {o x z p q a b c e w : I} {u v r l : V} {t : ℝ}

variable [Fintype I]
lemma auxiliary (A : Rows K I) (o x z : I) {P Q W : V}
    (hp : P ∈ U) (hq : Q ∈ U) (hw : W ∈ U) :
    ∃ B : Rows K (Expanded I (Option Bool)), Sharp B ∧ Keeps A (anchor (Option Bool)) B ∧
      ∃ i j k, let f := anchor (Option Bool) (I:=I)
               Mark B (f o) (f x) (f z) i P ∧ Mark B (f o) (f x) (f z) j Q ∧
               Mark B (f o) (f x) (f z) k W := by
  have : Nonempty I := ⟨o⟩
  let v : Option Bool → V
    | none => P
    | some false => Q
    | some true => W
  have h : ∀ i, v i ∈ U := by
    rintro (_|(_|_))
    · exact hp
    · exact hq
    · exact hw
  obtain ⟨B,s,k,h⟩ := A.plot (fun _ => o) (fun _ => x) (fun _ => z) v h
  exact ⟨B,s,k,_,_,_,h none,h (some false),h (some true)⟩

omit [Fintype I] in
lemma equalVector {θ : ℝ} (den : 0 < 1-θ*t) (eq : v-u=t • (l-r)) :
    mix (θ/(1-θ*t)) (mix (θ*t) u r) (mix (θ*t) v r) = mix (θ*t) u l := by
  have diff : mix (θ*t) v r - mix (θ*t) u r = (1-θ*t) • (v-u) := by unfold mix;module
  rw [show ∀ (s : ℝ) (a b : V), mix s a b = a + s • (b-a) from
    fun s a b => by unfold mix;module,diff,smul_smul,div_mul_cancel₀ _ den.ne',eq]
  unfold mix
  module

omit [Fintype I] in
lemma detour {d : Distance I} {i j k : I} {θ M : ℝ} (m : IsPseudo d)
    (m0 : 0 < M) (hθ : 0 < θ) (ht : t ∈ Set.Icc 0 1)
    (den : 0 < 1-θ*t) (ac : d a c ≤ M) (bc : d b c ≤ M)
    (f : Between d a c i (θ*t)) (g : Between d b c j (θ*t))
    (l : Between d i j k (θ/(1-θ*t)))
    (r : d i k ≤ (1-θ*t)*d a a + θ*t*d c e) :
    d a b ≤ t*d c e + 2*θ*M := by
  have mul := mul_nonneg hθ.le ht.1
  have up := mul_le_of_le_one_right hθ.le ht.2
  have h₁ : θ ≤ θ/(1-θ*t) := by
    rw [le_div_iff₀ den]
    exact mul_le_of_le_one_right hθ.le (sub_le_self _ mul)
  rw [m.self,mul_zero,zero_add,l.1,mul_assoc] at r
  have tr := le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right h₁ (Rows.dNonneg m i j)).trans r) hθ
  have ax := (mul_le_mul_of_nonneg_left ac mul).trans (mul_le_mul_of_nonneg_right up m0.le)
  have bx := (mul_le_mul_of_nonneg_left bc mul).trans (mul_le_mul_of_nonneg_right up m0.le)
  linarith only [tr,ax,bx,f.1,g.1,m.triangle a i b,m.triangle i j b,m.comm b j]


/-- Compare the parallel segments by moving each end of the first
segment a small fraction towards the initial point of the second. -/
theorem Sharp.parallelMarks (sh : Sharp A) (g : ExactHalf A o x z p q)
    (ma : Mark A o x z a u) (mb : Mark A o x z b v)
    (mc : Mark A o x z c r) (me : Mark A o x z e l)
    (ht : t ∈ Set.Icc 0 1) (eq : v-u=t • (l-r)) :
    A.sees fun d => d a b ≤ t*d c e := by
  obtain ⟨M,m0,cap⟩ := A.diameter
  apply sh.le (fun d => d a b) (fun d => t*d c e)
  intro ε he
  let θ := min (1/2) (ε/(2*M))
  have pos : 0 < θ := by unfold θ; positivity
  have small : θ ≤ 1/2 := min_le_left ..
  have err : 2*θ*M ≤ ε := by
    have h : θ ≤ ε/(2*M) := min_le_right ..
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*M)).mp h]
  have hθ := mul_le_of_le_one_right pos.le ht.2
  have ok : θ*t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg pos.le ht.1,by linarith only [small,hθ]⟩
  have den : 0 < 1-θ*t := by linarith only [small,hθ]
  have ratio : θ/(1-θ*t) ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg pos.le den.le,(div_le_one den).mpr ?_⟩
    linarith only [small,hθ]
  let f := anchor (Option Bool) (I:=I)
  apply sh.force f (fun d => d a b) (fun d => t*d c e + ε)
  intro C sub
  obtain ⟨D,s,k,i,j,h,lp,lq,lw⟩ := auxiliary C o x z
    (inside ma.1 mc.1 ok) (inside mb.1 mc.1 ok) (inside ma.1 me.1 ok)
  have geo := (g.sub sub).keep k
  have pa := s.onLine geo ok ((ma.sub sub).keep k) ((mc.sub sub).keep k) lp
  have pb := s.onLine geo ok ((mb.sub sub).keep k) ((mc.sub sub).keep k) lq
  have pe := s.onLine geo ok ((ma.sub sub).keep k) ((me.sub sub).keep k) lw
  have pc := s.onLine geo ratio lp lq (c:=h) (by rw [equalVector den eq];exact lw)
  have size := (Retained.top M) k (cap.filter_mono sub)
  refine ⟨D,k,?_⟩
  filter_upwards [D.meaning,pa,pb,pc,s.joint ok pa pe,size] with d m va vb vc h w
  exact (detour m m0 pos ht den (w a c) (w b c) va vb vc h).trans (add_le_add_right err _)

end InsertRows
