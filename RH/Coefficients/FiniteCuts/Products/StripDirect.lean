import RH.Coefficients.FiniteCuts.Products.Compose

/-! Ordinary reads have index zero. A positive index counts the
independent gains in the polynomial representative. In a product the
two errors are bounded by different convolutions at the same point. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Bose
noncomputable section
namespace Direct
variable {R L X : Type} [CommRing R] {T : Bose R L X}
    {G : ℝ} {p a b : ℕ} {x y : Signal R L X} {A B C D F : Set Plane}

private lemma nonneg (t : T.Taps x 0) (hx : On T p a G Aᶜ x) :
    ∃ f, T.Tag p a x f ∧ 0 ≤ f ∧ ∀ P, f P < G → P ∈ A := by
  obtain ⟨f,h,v⟩ := hx
  have r : T.Read x 0 := by rw [←Pair.pl_zero]; exact .tap t
  refine ⟨f ⊔ 0,h.sup (.read r),le_sup_right,fun P lt => ?_⟩
  exact Classical.byContradiction fun no => lt.not_ge ((v P no).trans (le_max_left ..))

private lemma convolution {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f.FiniteConv g := ⟨0, fun v => add_nonneg (hf v) (hg _)⟩

private lemma below {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {P : Plane} (lt : f.conv g P < G) :
    ∃ u v, u+v=P ∧ f u < G ∧ g v < G := by
  obtain ⟨u,v,rfl,h⟩ := (convolution hf hg).attain P
  rw [h] at lt
  exact ⟨u,v,rfl,(le_add_of_nonneg_right (hg _)).trans_lt lt,
    (le_add_of_nonneg_left (hf _)).trans_lt lt⟩

theorem scale (tx : T.Taps x 0) (ty : T.Taps y 0)
    (ax : On T p a G Aᶜ x) (ay : On T p 0 G Bᶜ y)
    (back : ∀ u ∈ A, ∀ v ∈ B, u+v ∈ F) :
    On T p a G Fᶜ (x*y) := by
  obtain ⟨f,tf,hf,af⟩ := nonneg tx ax
  obtain ⟨g,tg,hg,ag⟩ := nonneg ty ay
  refine ⟨_,tf.mul_profile tg.plain (convolution hf hg).le_add,fun P h => le_of_not_gt ?_⟩
  intro lt
  obtain ⟨u,v,rfl,l,r⟩ := below hf hg lt
  exact h (back u (af u l) v (ag v r))

theorem step (tx : T.Taps x 0) (ty : T.Taps y 0)
    (ax : On T p 0 G Aᶜ x) (ay : On T p 0 G Bᶜ y)
    (lx : On T p a G Cᶜ x) (ly : On T p b G Dᶜ y)
    (back : ∀ u ∈ A, ∀ v ∈ B, (u ∈ C ∨ v ∈ D) → u+v ∈ F) :
    On T p (a+b) G Fᶜ (x*y) := by
  obtain ⟨f,tf,hf,af⟩ := nonneg tx ax
  obtain ⟨g,tg,hg,ag⟩ := nonneg ty ay
  obtain ⟨l,tl,hl,al⟩ := nonneg tx lx
  obtain ⟨r,tr,hr,ar⟩ := nonneg ty ly
  have hn : 0 ≤ l ⊔ f := hl.trans le_sup_left
  have hn' : 0 ≤ r ⊔ g := hr.trans le_sup_left
  let q := (l ⊔ f).conv g ⊓ f.conv (r ⊔ g)
  have tag : T.Tag p (a+b) (x*y) q :=
    (tl.sup (.ordinary tf.plain)).joint (tr.sup (.ordinary tg.plain)) tf.plain tg.plain
      (fun _ _ => (min_le_left ..).trans ((convolution hn hg).le_add ..))
      (fun _ _ => (min_le_right ..).trans ((convolution hf hn').le_add ..))
  refine ⟨q,tag,fun P h => le_min (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
  · intro lt
    obtain ⟨u,v,rfl,a,b⟩ := below hn hg lt
    exact h (back u (af u (max_lt_iff.mp a).2) v (ag v b) (.inl (al u (max_lt_iff.mp a).1)))
  · intro lt
    obtain ⟨u,v,rfl,a,b⟩ := below hf hn' lt
    exact h (back u (af u a) v (ag v (max_lt_iff.mp b).2) (.inr (ar v (max_lt_iff.mp b).1)))

end Direct
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
