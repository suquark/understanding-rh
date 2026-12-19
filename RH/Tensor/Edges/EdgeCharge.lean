module
public import RH.Tensor.Edges.EdgeBudget
import all RH.Tensor.Edges.Crossing

/-! Only an upper bound is propagated through a factorization. At the
last step the left side is a product of edges and has an actual limit. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit.MovingEdges
variable {K I X Y : Type} [Field K] [Fintype I] {B : Kit K} {d : Distance I}
  {Ω : Type*} {F : Filter Ω}
  (r : MovingEdges B d F)

abbrev money [Finite X] (L : Layout I X) (T : X → K) (w : Ω) : ℝ :=
  r.price w (Raw.of L T).obj

def Charge [Finite X] (L : Layout I X) (T : X → K) (a : ℝ) : Prop :=
  T ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ w in F, r.money L T w ≤ a+ε

section
variable [Finite X] {L : Layout I X} {T : X → K} {M : Layout I Y} {U : Y → K}
  {a b : ℝ} {r}

lemma Charge.limit [F.NeBot] (h : r.Charge L T a) (nz : T ≠ 0)
    (c : Tendsto (r.money L T) F (𝓝 b)) : b ≤ a := by
  by_contra! bad
  obtain ⟨w,le,gt⟩ := ((h nz _ (half_pos (sub_pos.mpr bad))).and
    (c.eventually (lt_mem_nhds (show a + (b-a)/2 < b by linarith)))).exists
  exact gt.not_ge le

lemma Charge.res [Finite Y] (h : r.Charge L T a) (hr : L.Res T M U) :
    r.Charge M U a := by
  have hz : (Raw.of L T).obj.Res (Raw.of M U).obj := Obj.res_obj.mpr hr
  intro nu ε pos
  have nt := Raw.obj_ne.mp (hz.ne (Raw.obj_ne.mpr nu))
  exact ((r.res hz).and (h nt ε pos)).mono fun _ z => z.1.trans z.2

lemma Charge.pull [Finite Y] (h : r.Charge L T a) {f : Y → X} (hf : M.Local L f) :
    r.Charge M (fun y => T (f y)) a :=
  h.res (Layout.res_pull _ hf)

lemma Charge.contract [Fintype Y] {V : X × Y → K} (h : r.Charge (L.prod M) V a) :
    r.Charge L (fun x => ∑ y, V (x,y)) a :=
  h.res (Layout.res_contract ..)

lemma Charge.mul {T' : X → K} (h : r.Charge L T a) (k : r.Charge L T' b) :
    r.Charge L (fun x => T x * T' x) (a+b) := by
  apply Charge.pull (T := tmul T T') _ (L.local_id.prod L.local_id)
  intro ne ε pos
  obtain ⟨nt,nu⟩ := WireGeometry.tmul_ne.mp ne
  filter_upwards [r.mul (x:=(Raw.of L T).obj) (y:=(Raw.of L T').obj)
      (Raw.obj_ne.mpr nt) (Raw.obj_ne.mpr nu),h nt _ (half_pos pos),k nu _ (half_pos pos)]
    with w mul lt lu
  change r.money (L.prod L) (tmul T T') w = r.money L T w + r.money L T' w at mul
  rw [mul]
  linarith only [lt,lu]

/-- The finite comparison lists one singleton for each nonzero right entry.
Read the chosen entry on the same row, including when alternatives coincide. -/
lemma choose_entry (r : MovingEdges B d F) {x : Obj K I} (hx : x ≠ 0)
    (V : Menu K I) (pay : (B.rules I).use (Menu.single x hx) (atoms V)) :
    ∀ᶠ w in F, ∃ y ∈ V, y ≠ 0 ∧ r.price w x ≤ r.price w y := by
  have live (i) (h : i ∈ atoms V) : Menu.Atom i := by
    obtain ⟨_,_,ny,rfl⟩ := mem_atoms.mp h
    exact Menu.atom ny
  filter_upwards [r.law.trade hx _ live pay] with w hit
  obtain ⟨_,mem,z,hz,le⟩ := hit
  obtain ⟨y,hy,ny,rfl⟩ := mem_atoms.mp mem
  exact ⟨y,hy,ny,(show z = y from hz) ▸ le⟩

lemma sum_with_label {J : Type} [Finite J] (r : MovingEdges B d F) (L : Layout I X) (t : Bool → X → K)
    (nz : (∑ j, t j) ≠ 0) (g : J → I) (sub : L.supp ⊆ Set.range g) :
    ∀ᶠ w in F, ∃ j, t j ≠ 0 ∧
      r.money L (∑ j, t j) w ≤ r.money L (t j) w + r.price w (Raw.label K g Bool).obj := by
  have n : (Raw.of L (∑ j, t j)).obj ≠ 0 := Raw.obj_ne.mpr nz
  let V := summands L t g n
  have pay := (B.sums I) L t g sub n
  have h : ∀ᶠ w in F, ∀ j, (Raw.of L (t j)).obj ≠ 0 →
      r.price w ((Raw.of L (t j)).obj * (Raw.label K g Bool).obj) =
        r.money L (t j) w + r.price w (Raw.label K g Bool).obj := by
    apply eventually_all.mpr
    intro j
    by_cases z : (Raw.of L (t j)).obj = 0
    · exact Eventually.of_forall fun _ hn => (hn z).elim
    exact (r.mul z (Raw.label_ne K g Bool)).mono fun _ a _ => a
  filter_upwards [r.choose_entry n V pay,h] with w hit h
  obtain ⟨y,hy,ny,p⟩ := hit
  obtain ⟨j,rfl⟩ := (show ∃ j, (Raw.of L (t j)).obj * (Raw.label K g Bool).obj = y from hy)
  have nj := (mul_ne_zero_iff.mp ny).1
  exact ⟨j,Raw.obj_ne.mp nj,p.trans_eq (h j nj)⟩

lemma sum_hit (r : MovingEdges B d F) (L : Layout I X) (t : Bool → X → K)
    (nz : (∑ j, t j) ≠ 0) :
    ∀ᶠ w in F, ∃ j, t j ≠ 0 ∧
      r.money L (∑ j, t j) w ≤ r.money L (t j) w + r.price w (Raw.label K (id : I → I) Bool).obj :=
  r.sum_with_label L t nz id (by simp)

lemma Charge.add {T' : X → K} (h : r.Charge L T a) (k : r.Charge L T' b)
    {c : ℝ} (cost : ∀ᶠ w in F, r.price w (Raw.label K (id : I → I) Bool).obj ≤ c) :
    r.Charge L (T+T') (max a b + c) := by
  intro ne ε he
  let t := fun i : Bool => cond i T T'
  have eq : ∑ i, t i = T+T' := by simp [t]
  have choose (i) : ∀ᶠ w in F, t i ≠ 0 → r.money L (t i) w ≤ max a b + ε := by
    by_cases z : t i = 0
    · exact Eventually.of_forall fun _ u => (u z).elim
    cases i
    · exact (k z ε he).mono fun _ u _ => u.trans (add_le_add_left (le_max_right ..) _)
    · exact (h z ε he).mono fun _ u _ => u.trans (add_le_add_left (le_max_left ..) _)
  rw [←eq]
  filter_upwards [r.sum_hit L t (eq.symm ▸ ne),cost,eventually_all.mpr choose] with w hit small good
  obtain ⟨j,nj,v⟩ := hit
  exact v.trans ((add_le_add (good j nj) small).trans_eq (add_right_comm ..))

lemma wire_limit (r : MovingEdges B d F) (i j : I) (U : Type) [Finite U] [Nonempty U] :
    Tendsto (r.money (Layout.wire i j U) (Tensor.wire U K)) F (𝓝 (d i j * bits U)) :=
  r.wire i j U

lemma wire_charge (r : MovingEdges B d F) (i j : I) (U : Type) [Finite U] [Nonempty U] :
    r.Charge (Layout.wire i j U) (Tensor.wire U K) (d i j * bits U) :=
  fun _ _ he => ((r.wire_limit i j U).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he))).mono fun _ h => h.le

lemma at_charge (r : MovingEdges B d F) {i : I} (h : L.At i T) : r.Charge L T 0 := by
  intro ne ε he
  filter_upwards [r.res (Obj.Res.pure (r:=Raw.of L T) one_ne_zero h.pure), r.unit] with w p q
  exact p.trans (by rw [q,zero_add];exact he.le)

lemma Charge.send [Fintype Y] [Nonempty Y] {i j : I} {T : X × Y → K}
    (h : r.Charge (L.prod (.atom j Y)) T a) {f : X → Y} (hf : L.At i f) :
    r.Charge L (fun x => T (x,f x)) (a + d i j * bits Y) := by
  have hk : (L.prod (.atom j Y)).Local (Layout.wire i j Y) (fun x => (f x.1, x.2)) :=
    (hf.local_atom.comp (Layout.local_fst _ _)).prod (Layout.local_snd _ _)
  classical
  simpa [Tensor.wire] using (h.mul ((r.wire_charge _ _ _).pull hk)).contract

end
end Certified.Kit.MovingEdges
end
