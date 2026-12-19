module
public import RH.Prices.Market.RowGrid
public import RH.Prices.Transit.StockPrice
public import RH.Prices.Layer.StockMotionRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S T I : Type} [Field K] {A : Rows K S} {B : Rows K T} {C : Rows K I}

open Cube
open ShortFit.Batch (gridTensor grid_live)
variable {w : Cube.Checked.Outline K} {γ : ℝ} {D C₀ Y : Menu K w.B}
  {z : Obj K S} {L : Finset (Obj K S × ℝ)} {d : Device K S w.B}

lemma pay_pins (Q : Rows K T) (f : w.B → T) (V : Menu K w.B) :
    ∀ᶠ p in Q.rows, pay (p ∘ Obj.map f) (V*Menu.single w.pins w.live) =
      pay (p ∘ Obj.map f) V + p (Obj.map f w.pins) := by
  have test := pay_mul (viewed Q f) V (Menu.single w.pins w.live)
  filter_upwards [eventually_map.mp test] with p k
  exact k.trans (congrArg (pay (p ∘ Obj.map f) V + ·) (pay_single _ _))

lemma mapped_twice (p : Price K T) (f : S → I) (i : I → T) :
    (p ∘ Obj.map i) ∘ Obj.map f = p ∘ Obj.map (i ∘ f) :=
  funext fun _ => congrArg p (Obj.map_map ..)

lemma pay_shift {i : S → T} {δ : ℝ} {P R : Menu K S}
    (ext : Preserves A.rows i B.rows)
    (h : ∀ᶠ p in A.rows, pay p P + δ ≤ pay p R) :
    ∀ᶠ p in B.rows, pay (p ∘ Obj.map i) P + δ ≤ pay (p ∘ Obj.map i) R := by
  have step (x) (hx : x ∈ P) : ∀ᶠ p in B.rows, p (Obj.map i x) + δ ≤ pay (p ∘ Obj.map i) R := by
    let l (y : Obj K S) : Line (Obj K S) := .sub (.var x) (.sub (.var y) (.fixed δ))
    let r : Patch.Choice (Obj K S) := R.finite.toFinset.image fun y => {l y}
    have ok : Valid A.rows id r := by
      intro e he
      filter_upwards [h] with p t
      obtain ⟨y,m,k⟩ := pay_max p R
      have g := (add_le_add_left (le_pay p hx) δ).trans (t.trans_eq k)
      exact ⟨{l y},Finset.mem_image.mpr ⟨y,by simpa using m,rfl⟩,fun a ha =>
        (Finset.mem_singleton.mp ha).symm ▸ (sub_nonpos.mpr (le_sub_iff_add_le.mpr g)).trans he.le⟩
    filter_upwards [ext _ ok] with p k
    obtain ⟨_,m,v⟩ := k
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp m
    have t := v _ (Finset.mem_singleton_self _)
    exact (le_sub_iff_add_le.mp (sub_nonpos.mp t)).trans
      (le_pay (p ∘ Obj.map i) (show y ∈ R by simpa using u))
  filter_upwards [(eventually_all_finite P.finite).mpr step] with p all
  obtain ⟨x,hx,e⟩ := pay_max (p ∘ Obj.map i) P
  rw [e]
  exact all _ hx

def TestsAt (w : Cube.Checked.Outline K) (γ : ℝ) (D C Y : Menu K w.B) :=
  ∀ A : Rows K w.B, ∀ᶠ p in A.rows, Frontier w γ D C Y p

theorem window (off : TestsAt w γ D C₀ Y) (A : Rows K T) (f : w.B → T) :
    ∃ Q : Rows K T, Leads A id Q ∧
      ((Settled Q.rows id ∧ (∀ᶠ p in Q.rows, let q := p ∘ Obj.map f
        Pass w q ∧ pay q D ≤ pay q C₀ + (γ-1) ∧ pay q C₀ + (γ-10) ≤ pay q Y)) ∨
      ∀ᶠ p in Q.rows, let q := p ∘ Obj.map f
        pay q D ≤ pay q C₀ ∧ pay q C₀ + w.C * label q id ≤ pay q Y) := by
  let c := (Raw.edge K w.start w.stop (Fin 2)).obj
  obtain ⟨R,cl,leads,e⟩ := unitRows A (Obj.map f c)
  let outside (p : Price K T) := let q := p ∘ Obj.map f
    pay q D ≤ pay q C₀ ∧ pay q C₀ + w.C * label q id ≤ pay q Y
  by_cases h : ∃ᶠ p in R.rows, outside p
  · obtain ⟨Q,sub,all⟩ := restrict R h
    exact ⟨Q,leads.then (leads_sub sub),Or.inr all⟩
  refine ⟨R,leads,Or.inl ⟨cl,?_⟩⟩
  filter_upwards [e,not_frequently.mp h,eventually_map.mp (off (viewed R f))] with p k no y
  let q := p ∘ Obj.map f
  obtain ⟨pos,pass,lo,hi⟩ := y.resolve_right no
  have one : q c = 1 := k.resolve_left pos.ne'
  change Pass w (fun x => q x / q c) at pass
  change pay q D ≤ pay q C₀ + (γ-1)*q c at lo
  change pay q C₀ + (γ-10)*q c ≤ pay q Y at hi
  rw [one] at pass lo hi
  simpa only [div_one,mul_one] using And.intro pass (And.intro lo hi)

lemma grid_price [Finite S] (hz : z ≠ 0) (Q : Rows K (w.B ⊕ d.X)) :
    ∀ᶠ p in Q.rows, p (gridTensor d z) = p d.scaffold.obj + ∑ i, p (d.place i z) := by
  have nz (i) : d.place i z ≠ 0 := by simpa [Device.place] using hz
  filter_upwards [Q.product Finset.univ _ nz,
    Q.laws.mul d.live (right_ne_zero_of_mul (grid_live d hz))] with p h e
  exact e.trans (congrArg (p d.scaffold.obj + ·) h)

theorem grounded [Finite S] (h : Good w γ z L d) (hz : z ≠ 0)
    (off : TestsAt w γ D C₀ Y) (f : w.B → T) :
    Lower Sum.inl d.J (Menu.map f (D * Menu.single w.pins w.live)) (Menu.map f C₀)
      (Obj.map (Sum.map f id) (gridTensor d z)) := by
  intro A
  let F := Sum.map f (id : d.X → d.X)
  let i : T → T ⊕ d.X := Sum.inl
  obtain ⟨Q,g,case⟩ := window off A (i ∘ f)
  let U := viewed Q F
  have seen : ∀ᶠ p in Q.rows, p (Obj.map F (gridTensor d z)) =
      p (Obj.map F d.scaffold.obj) + ∑ j, p (Obj.map F (d.place j z)) :=
    eventually_map.mp (grid_price hz U)
  refine ⟨Q,g,?_⟩
  have enough : ∀ᶠ p in Q.rows,
      d.J * (pay (p ∘ Obj.map (i ∘ f)) D + p (Obj.map (i ∘ f) w.pins) -
        pay (p ∘ Obj.map (i ∘ f)) C₀) ≤ p (Obj.map F (gridTensor d z)) := by
    rcases case with ⟨cl,near⟩ | far
    · have ok : ∀ᶠ u in U.rows, Pass w (u ∘ Obj.map Sum.inl) := by
        apply eventually_map.mpr
        filter_upwards [near] with p r
        rw [mapped_twice]
        exact r.1
      have low := h.lower U (viewed_settled cl F) ok
      filter_upwards [eventually_map.mp low,near,seen] with p a b e
      rw [e]
      simp only [Function.comp_apply,Obj.map_map] at a
      refine le_trans ?_ a
      have t := b.2.1
      let q := p ∘ Obj.map (i ∘ f)
      change pay q D ≤ pay q C₀ + (γ-1) at t
      change (d.J:ℝ) * (pay q D + q w.pins - pay q C₀) ≤ d.J * (q w.pins + γ - 1)
      exact mul_le_mul_of_nonneg_left (by linarith only [t]) (Nat.cast_nonneg _)
    · have cost : ∀ᶠ p in Q.rows, ∀ j, 0 ≤ p (Obj.map F (d.place j z)) :=
        eventually_all.mpr fun j => Q.laws.nonneg _
      filter_upwards [eventually_map.mp (h.floor U),far,seen,cost] with p a b e free
      rw [e]
      simp only [Function.comp_apply,Obj.map_map] at a
      refine le_add_of_le_of_nonneg (le_trans ?_ a) (Finset.sum_nonneg fun j _ => free j)
      have t := b.1
      change (d.J:ℝ) * (_ + _ - _) ≤ d.J * p (Obj.map (i ∘ f) w.pins)
      exact mul_le_mul_of_nonneg_left (by linarith only [t]) (Nat.cast_nonneg _)
  filter_upwards [enough,pay_pins (w:=w) Q (i ∘ f) D] with p k u
  rw [pay_map,pay_map,mapped_twice,u]
  exact k
end FiniteStock
