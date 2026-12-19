module
public import RH.Prices.Fractions.Stabilize

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype I] {A : Rows K I} {r s t : ℝ} {o i a b c : I}

theorem Rows.oneMore (A : Rows K I) (a b : I) (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K (Option I), Sharp B ∧ Keeps A some B ∧
      B.sees (fun d => Between d (some a) (some b) none t) := by
  have : Nonempty I := ⟨a⟩
  obtain ⟨B,f,k,p⟩ := A.mix some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  exact ⟨B,f,k,p.mono fun _ x => x.1 none⟩

lemma Sharp.ordered (sh : Sharp A)
    (ha : A.sees fun d => Between d o i a s)
    (hb : A.sees fun d => Between d o i b t)
    (hs : s ∈ Set.Icc 0 1) (hst : s < t) :
    A.sees fun d => d a b = (t-s)*d o i := by
  have ht := hs.1.trans_lt hst
  have frac : s/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hs.1 ht.le,(div_le_one ht).mpr hst.le⟩
  have up : A.sees (fun d => d a b ≤ (t-s)*d o i) := by
    apply sh.force some (fun d => d a b) (fun d => (t-s)*d o i)
    intro B sub
    obtain ⟨C,f,k,p⟩ := B.oneMore o b frac
    have h := k.between (a:=o) (b:=i) (c:=b) (t:=t) (hb.filter_mono sub)
    have l : C.sees fun d => d none (some b) = (t-s)*d (some o) (some i) := by
      filter_upwards [p,h] with _ v w
      rw [v.2,w.1,sub_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ ht.ne',sub_mul]
    have e : C.sees fun d => Between d (some o) (some i) none s := by
      filter_upwards [p,h,l,C.meaning] with _ v w q m
      have left := v.1
      rw [w.1,← mul_assoc,div_mul_cancel₀ _ ht.ne'] at left
      refine ⟨left,?_⟩
      linarith only [m.triangle none (some b) (some i),m.triangle (some o) none (some i),
        w.2,left,q]
    have eq := same (p:=some a) f hs (k.between (ha.filter_mono sub)) e
    refine ⟨C,k,?_⟩
    filter_upwards [l,eq,C.meaning] with p g u m
    have v := m.triangle (some a) none (some b)
    rw [u,zero_add,g] at v
    exact v
  filter_upwards [up,A.meaning,ha,hb] with p g m u v
  exact le_antisymm g (by linarith only [u.1,v.1,m.triangle o a b])

lemma Sharp.along (sh : Sharp A)
    (ha : A.sees fun d => Between d o i a s)
    (hb : A.sees fun d => Between d o i b t)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    A.sees fun d => d a b = |s-t| * d o i := by
  rcases lt_trichotomy s t with h|rfl|h
  · filter_upwards [sh.ordered ha hb hs h] with _ g
    rw [g,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  · filter_upwards [same sh hs ha hb] with _ g
    simp only [g,sub_self,abs_zero,zero_mul]
  · filter_upwards [sh.ordered hb ha ht h,A.meaning] with _ g m
    rw [m.comm,g,abs_of_pos (sub_pos.mpr h)]

lemma Sharp.alongPart (sh : Sharp A)
    (ha : A.sees fun d => Between d o i a r)
    (hb : A.sees fun d => Between d o i b s)
    (hc : A.sees fun d => Between d o i c ((1-t)*r+t*s))
    (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    A.sees fun d => Between d a b c t := by
  have hu : (1-t)*r+t*s ∈ Set.Icc (0:ℝ) 1 := by
    have h := sub_nonneg.mpr ht.2
    constructor
    · exact add_nonneg (mul_nonneg h hr.1) (mul_nonneg ht.1 hs.1)
    · linarith only [mul_le_mul_of_nonneg_left hr.2 h,mul_le_mul_of_nonneg_left hs.2 ht.1]
  filter_upwards [sh.along ha hc hr hu,sh.along ha hb hr hs,sh.along hc hb hu hs] with _ u v w
  unfold Between
  rw [u,v,w,show r-((1-t)*r+t*s)=t*(r-s) by ring,
    show (1-t)*r+t*s-s=(1-t)*(r-s) by ring, abs_mul,abs_mul,
    abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  constructor <;> ring

end InsertRows
