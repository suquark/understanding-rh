module
public import RH.Prices.Fractions.Stairs

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype I] {A : Rows K I} {x y p q : I} {t : ℝ}

theorem same (s : Sharp A) (ht : t ∈ Set.Icc 0 1)
    (hp : A.sees fun d => Between d x y p t)
    (hq : A.sees fun d => Between d x y q t) :
    A.sees (fun d => d p q = 0) := by
  have le : A.sees (fun d => d p q ≤ 0) := by
    apply s.le (fun d => d p q) (fun _ => 0)
    intro ε he
    obtain ⟨M,mp,cap⟩ := A.diameter
    obtain ⟨m,mm⟩ := exists_nat_gt (2*M^2/ε^2)
    have pos : (0:ℝ) < m := lt_trans (by positivity) mm
    let h := (1-t)/(m:ℝ)
    have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr ht.2) pos.le
    have ident : (m:ℝ)*h = 1-t := by unfold h; field_simp
    have step {z : I} (k : A.sees fun d => Between d x y z t) :
        A.sees fun d => position d x y z m h := by
      filter_upwards [k] with r l
      unfold position
      rw [← mul_assoc,ident,l.1,l.2]
      exact ⟨by linarith,le_rfl⟩
    filter_upwards [stairs m m hh s x y p q (step hp) (step hq),cap,hp,A.meaning]
      with w k bound v metric
    have leg : (m:ℝ)*(h*distTable w x y) = distTable w p y := by
      rw [← mul_assoc,ident,v.2]
    have sq := pow_le_pow_left₀ (Rows.dNonneg metric _ _) k 2
    rw [mul_pow,stride_sq pos.le pos.le] at sq
    rw [zero_add]
    apply le_of_sq_le_sq _ he.le
    apply le_of_mul_le_mul_left _ pos
    have c := pow_le_pow_left₀ (Rows.dNonneg metric _ _) (bound p y) 2
    rw [← leg] at c
    linarith only [mul_le_mul_of_nonneg_left sq pos.le,c,(div_lt_iff₀ (by positivity)).mp mm]

  filter_upwards [le,A.meaning] with w k v
  exact le_antisymm k (Rows.dNonneg v p q)

/-- A finite tolerance at the two routes suffices for the convexity
bound at any prescribed positive tolerance, with no fixed distance table. -/
theorem Rows.joint (A : Rows K I) (a b c x y z : I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h : A.sees (fun d => Between d a b c t))
    (j : A.sees (fun d => Between d x y z t)) (ε : ℝ) (he : 0 < ε) :
    A.sees (fun d => d c z ≤ (1-t)*d a x+t*d b y+ε) := by
  let i : I → I ⊕ Bool := Sum.inl
  have : Nonempty I := ⟨a⟩
  refine A.force i (fun d => d c z) (fun d => (1-t)*d a x+t*d b y) ?_ (by wire_linear) (by wire_linear) ε he
  intro B sub
  let l : Bool → I := fun e => if e then x else a
  let r : Bool → I := fun e => if e then y else b
  obtain ⟨C,sharpC,bc,pts⟩ := B.add l r ht
  have u := bc.between (a:=a) (b:=b) (c:=c) (t:=t) (h.filter_mono sub)
  have v := bc.between (a:=x) (b:=y) (c:=z) (t:=t) (j.filter_mono sub)
  have s₁ := same (A:=C) (x:=i a) (y:=i b) (p:=i c) (q:=.inr false) sharpC ht u (pts.mono fun _ w => w.1 false)
  have s₂ := same (A:=C) (x:=i x) (y:=i y) (p:=.inr true) (q:=i z) sharpC ht (pts.mono fun _ w => w.1 true) v
  refine ⟨C,bc,?_⟩
  filter_upwards [s₁,s₂,pts,C.meaning] with p s t' w m
  have k := m.triangle (i c) (.inr false) (i z)
  have n := m.triangle (.inr false) (.inr true) (i z)
  rw [s,zero_add] at k
  rw [t',add_zero] at n
  exact k.trans (n.trans (w.2 false true))

theorem joint [F.NeBot] (law : Sheet F id) (cap : Bounded F) (a b c x y z : I)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h : ∀ᶠ p in F, Between (distTable p) a b c t)
    (j : ∀ᶠ p in F, Between (distTable p) x y z t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in F, distTable p c z ≤ (1-t)*distTable p a x+t*distTable p b y+ε :=
  Rows.joint ⟨F,inferInstance,law,cap⟩ a b c x y z ht h j ε he

theorem Sharp.joint (s : Sharp A) {a b c x y z : I} {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (h : A.sees (fun d => Between d a b c t)) (j : A.sees (fun d => Between d x y z t)) :
    A.sees (fun d => d c z ≤ (1-t)*d a x+t*d b y) :=
  s.le (fun d => d c z) (fun d => (1-t)*d a x+t*d b y) (A.joint a b c x y z ht h j)

end InsertRows
