module
public import RH.Coefficients.FiniteCuts.Clock.PlanarClock

/-! Check the original matrix criterion using finite containments.
The bookkeeping of matrix products follows Clock/Geometry/Observed. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
namespace Planar
open Tables Clock
variable {R L X J : Type} [CommRing R] [Fintype L] [Encodable L] [Encodable J]
    {E : Tables.Run R L X J} {C : Type} [Fintype C]
open Clock.Geometry
variable {p : Params} {c : Clock.Geometry.Frame p} {g : Grid c}

def fromCell (g : Grid c) (i : g.Bin) (n : ℕ) : Set Plane :=
  {P | c.Target n P → P ∈ g.fan.cover i ∧ c.Forward n P}

def state (E : Tables.Run R L X J) (g : Grid c) (i : g.Bin) (n h : ℕ) :
    Submodule R (Form R L) :=
  within E E.m (fromCell g i n) ⊓ within E h {P | ¬ c.Target n P}

lemma state_iff {i : g.Bin} {n h : ℕ} {x : Form R L} :
    x ∈ state E g i n h ↔
    inside E E.m x (fromCell g i n) ∧ inside E h x {P | ¬ c.Target n P} := Iff.rfl

lemma state_mono {i : g.Bin} {n n' h h' : ℕ} (hn : n ≤ n') (hh : h' ≤ h) :
    state E g i n h ≤ state E g i n' h' := by
  intro x hx
  obtain ⟨u,v⟩ := state_iff.mp hx
  refine state_iff.mpr ⟨u.mono ?_,(v.lower hh).mono ?_⟩
  · intro z hz ht
    have k := hz (retreat hn ht)
    exact ⟨k.1,advance hn k.2⟩
  · exact fun _ hz ht => hz (retreat hn ht)

lemma full {i : g.Bin} {n h : ℕ} {x : Form R L} (hm : E.m ≤ h) :
    x ∈ state E g i n h ↔ inside E E.m x {P | ¬ c.Target n P} := by
  constructor
  · exact fun hx => (state_iff.mp hx).2.lower hm
  · intro hx
    exact state_iff.mpr ⟨hx.mono fun _ hz ht => (hz ht).elim,hx.top h⟩

def grade (E : Tables.Run R L X J) (g : Grid c) (d e : ℕ) : AddSubgroup (Matrix g.Bin g.Bin (Module.End R (Form R L))) where
  carrier := {M | ∀ (i j : g.Bin) (n h : ℕ), n + d ≤ 2 * p.k →
    ∀ x ∈ state E g j n h, M i j x ∈ state E g i (n + d) (h + e)}
  zero_mem' _ _ _ _ _ _ _ := Submodule.zero_mem _
  add_mem' hM hN i j n h hn x hx :=
    Submodule.add_mem _ (hM i j n h hn x hx) (hN i j n h hn x hx)
  neg_mem' hM i j n h hn x hx :=
    Submodule.neg_mem _ (hM i j n h hn x hx)



/-- Path potential used with the correction formula criterion. -/
def pot (E : Tables.Run R L X J) (g : Grid c) : Pot g.Bin (Module.End R (Form R L)) where
  grade := grade E g
  mono hd hc _ hM i j n h hn x hx :=
    state_mono (Nat.add_le_add_left hd n) (Nat.add_le_add_left hc h)
      (hM i j n h ((Nat.add_le_add_left hd n).trans hn) x hx)
  one_mem i j n h hn x hx := by
    rw [Matrix.one_apply]
    split
    · subst j
      exact hx
    · exact Submodule.zero_mem _
  mul_mem {d e c g M N} hM hN i j n h hn x hx := by
    rw [Matrix.mul_apply, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    have hne : n + e ≤ 2 * p.k := by omega
    have hned : n + e + d ≤ 2 * p.k := by omega
    rw [add_comm d e, ← add_assoc n e d, add_comm c g, ← add_assoc h g c]
    exact hM i r (n + e) (h + g) hned _ (hN r j n h hne x hx)
  mask_mem t _ hM i j n h hn x hx := by
    rw [mask_apply]
    split
    · exact hM i j n h hn x hx
    · exact Submodule.zero_mem _


variable (D : FanMaps E g.fan.cover)
variable {i j : g.Bin} {n h b : ℕ} {x u : Form R L}

/-- A block first multiplies by u and then projects onto bin i.
On the forward and backward intersection only ordinary vector sums occur. -/
theorem block {F H : Set Plane}
    (hu : inside E E.m u F) (hl : ∀ Q ∈ F, c.Letter Q) (_hn : n < 2*p.k)
    (hx : x ∈ state E g j n h) (low : inside E b u H)
    (gain : ∀ Q ∈ F, ∀ P : Plane, c.Forward n P → c.Target (n+1) (Q+P) →
      P ∈ g.fan.cover j → Q+P ∈ g.fan.cover i → b = 0 ∨ (Q ≠ 0 ∧ Q ∉ H)) :
    D.mat u i j x ∈ state E g i (n+1) (h+b) := by
  obtain ⟨src,cred⟩ := state_iff.mp hx
  rw [D.mat_apply,state_iff]
  constructor
  · apply (D.respect i (hu.carry src)).mono
    rintro _ ⟨⟨Q,P,rfl,hQ,hP,_⟩,hi⟩ ht
    have step := c.step (P:=P) (n:=n) (hl Q hQ)
    exact ⟨hi,step.1 (hP (step.2 ht)).2⟩
  · by_cases h0 : b = 0
    · subst b
      rw [add_zero]
      apply (D.respect i (hu.carry cred)).mono
      rintro _ ⟨⟨Q,P,rfl,hQ,hP,_⟩,_⟩ ht
      exact hP ((c.step (P:=P) (n:=n) (hl Q hQ)).2 ht)
    rw [add_comm]
    apply (D.respect i (hu.product src low cred)).mono
    rintro _ ⟨⟨Q,P,rfl,hQ,hP,bad⟩,hi⟩ ht
    have back := (c.step (P:=P) (n:=n) (hl Q hQ)).2 ht
    obtain ⟨hj,hf⟩ := hP back
    obtain ⟨nz,pass⟩ := (gain Q hQ P hf ht hj hi).resolve_left h0
    exact bad.elim pass fun hb => hb.elim (fun h => h back) (fun e => nz e.1)

theorem ordinary (hu : inside E E.m u {Q | c.Letter Q}) :
    D.mat u ∈ (pot E g).grade 1 0 := by
  intro i j n h hn x hx
  exact block D hu (fun _ v => v) hn hx (inside.bottom E u ∅)
    (fun _ _ _ _ _ _ _ => Or.inl rfl)

theorem middle {F : Set Plane} (hu : inside E E.m u F) (hl : ∀ Q ∈ F, c.Letter Q)
    (hn : 0 ∉ F) (hs : inside E 1 u ∅) :
    D.mat u ∈ (pot E g).grade 1 1 := by
  intro i j n h h' x hx
  exact block D hu hl h' hx hs fun Q hQ _ _ _ _ _ =>
    Or.inr ⟨fun heq => hn (heq ▸ hQ),fun k => k⟩

theorem slow {F : Set Plane} (hu : inside E E.m u F) (hl : ∀ Q ∈ F, c.Letter Q)
    (lo : ∀ Q ∈ F, Q 0 ≤ p.a/4) :
    mask (fun i j => p.a ≤ g.time i - g.time j) (D.mat u) ∈ (pot E g).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i fast
    apply block D hu hl hn hx (hu.top p.m)
    intro Q hQ P hf ht hj hi
    exact ((direct_speed hn (hl Q hQ) hf ht hj hi).1 (lo Q hQ)).not_ge fast |>.elim
  · exact Submodule.zero_mem _

theorem fast {F : Set Plane} (hu : inside E E.m u F) (hl : ∀ Q ∈ F, c.Letter Q)
    (hi : ∀ Q ∈ F, 4*p.b ≤ Q 0) :
    mask (fun i j => g.time i - g.time j < p.b) (D.mat u) ∈ (pot E g).grade 1 p.m := by
  intro i j n h hn x hx
  rw [mask_apply]
  split
  · rename_i slow'
    apply block D hu hl hn hx (hu.top p.m)
    intro Q hQ P hf ht hj hi'
    exact slow'.not_ge ((direct_speed hn (hl Q hQ) hf ht hj hi').2 (hi Q hQ)) |>.elim
  · exact Submodule.zero_mem _


end Planar
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
