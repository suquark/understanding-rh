module
public import RH.Prices.Interpolate.ProjectedWords

@[expose] public section
/-! A single marked product protects all required old prices. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorPrice.Menu
open ShortFit Filter Receipts
open scoped Classical Pointwise
noncomputable section
namespace InsertRows
variable {K S T : Type} [Field K] [Finite S] [Finite T]
variable (i : S → T) (f : Bool → T → S) (t : Bool → ℚ)
    (u : Obj K S → ℚ) {z : Obj K S} (hz : z ≠ 0) (L : ℝ)
    {F : Filter (Obj K S → ℝ)} [F.NeBot] (law : Sheet F id)

def issue : ShortFit.Book K T where
  mark X := X = Menu.map i (single z hz)
  fee X := (fee f t u X : ℝ)
  minimum _ := L

omit [Finite S] [Finite T] in
include law in
private theorem cap_word {V : Set (Ticket K S)} {D : ℚ} {Y : Menu K T}
    (r : Receipt (I:=Bool) i Y) (h : r.V = V) (d : r.D = D) (hp : 0 ≤ r.b)
    (cover : ∀ a ∈ V, ∀ᶠ p in F, p a.1 ≤ (cost a:ℝ)) :
    ∀ᶠ p in F, ∀ y ∈ r.Z, p y ≤ (r.b:ℝ) + D := by
  let a : Face K S := ⟨F,inferInstance,law⟩
  subst V D
  apply (eventually_all_finite r.Z.finite).mpr
  rintro _ (rfl|⟨b,⟨m,le⟩,rfl⟩)
  · exact law.one.mono fun _ e => e.trans_le (by exact_mod_cast add_nonneg hp r.pos)
  exact (a.word_bound cover m).mono fun _ e => e.trans (by exact_mod_cast le)

omit [Finite S] in
include law hz in
theorem works (left : ∀ j, Function.LeftInverse (f j) i)
    (nn : ∀ j, 0 ≤ t j) (unit : ∑ j, t j = 1) (nu : ∀ a, 0 ≤ u a)
    (upper : ∀ a, ∀ᶠ p in F, p a ≤ (u a:ℝ))
    (lower : ∀ᶠ p in F, L ≤ p z) : (issue i f t u hz L).Works := by
  intro s
  let B := (insert 1 s).sup' (Finset.insert_nonempty ..) id
  let M := Menu.map (f false) B ⊔ Menu.map (f true) B
  let V := insert 1 (ticket u '' (M : Set (Obj K S)))
  have fin : V.Finite := (M.finite.image _).insert _
  have e : 1 ∈ V := Set.mem_insert ..
  let D := Finset.univ.sup' Finset.univ_nonempty (fun a : M => u a)
  have cap (x) (hx : x ∈ M) : u x ≤ D :=
    Finset.le_sup' (fun a : M => u a) (Finset.mem_univ (⟨x,hx⟩ : M))
  obtain ⟨x,hx⟩ := M.nonempty
  have nd := (nu x).trans (cap x hx)
  have costed (a) (m : a ∈ V) : 0 ≤ cost a ∧ cost a ≤ D := by
    rcases m with rfl|⟨y,hy,rfl⟩
    · exact ⟨le_rfl,nd⟩
    exact ⟨nu y,cap y hy⟩
  have cover (a) (m : a ∈ V) : ∀ᶠ p in F, p a.1 ≤ (cost a:ℝ) := by
    rcases m with rfl|⟨y,_,rfl⟩
    · exact law.one.mono fun _ p => p.trans_le (by simp [cost_one])
    exact upper y
  let C := Menu.map i (single z hz)
  have cheap := budget f t e
  refine ⟨pay f t V,D,C,L,fun X => ?_,cheap,?_,?_,?_⟩
  · change 0 ≤ (fee f t u X : ℝ)
    exact_mod_cast fee_pos f t u nn nu X
  · intro X mem
    apply given f t u nn nu
    intro y hy j
    have sub : X ≤ B := Finset.le_sup' id (Finset.mem_insert_of_mem mem)
    apply Set.mem_insert_of_mem
    refine ⟨_,?_,rfl⟩
    cases j
    · exact Or.inl (Menu.mem_map.mpr ⟨y,sub hy,rfl⟩)
    · exact Or.inr (Menu.mem_map.mpr ⟨y,sub hy,rfl⟩)
  · intro X _ m
    have eq : X = C := m
    exact ⟨1,0,by rw [eq,mul_one];exact Cert.laws.refl _,cheap.one,(zero_add L).le⟩
  rintro n b ⟨Y,k,q,tx,nq,le,sup⟩
  let r : Receipt (I:=Bool) i Y := ⟨f,left,t,nn,unit,V,fin,k,D,q,nd,costed,fun y h _ => sup y h⟩
  have cert : Cert (single (z^n) (pow_ne_zero n hz)) r.Z := by
    have a : Cert (Menu.map i ((single z hz)^n)) Y := by rw [map_pow]; exact tx
    apply Cert.comp _ (Cert.reduce r a)
    exact Cert.laws.of_le (Menu.le_iff.mpr (Set.singleton_subset_iff.mpr (Menu.pow_mem rfl n)))
  have prices := cap_word i law r (V:=V) (D:=D) rfl rfl nq cover
  obtain ⟨p,⟨y,hy,a⟩,hi,lo,eq⟩ :=
    ((law.tx (pow_ne_zero n hz) cert).and (prices.and (lower.and (law.pow z n)))).exists
  calc
    L * n ≤ (n:ℝ) * p z := by rw [mul_comm];exact mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg n)
    _ = p (z^n) := eq.symm
    _ ≤ p y := a
    _ ≤ (q:ℝ) + D := hi y hy
    _ ≤ b + D := add_le_add_left le _

end InsertRows
