import RH.Geometry.Reflection.Rows.Flags
import RH.Geometry.Reflection.Rows.Witness
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window ShortFit Patch
open scoped Classical
open Filter Unfixed InsertRows
noncomputable section
namespace FiniteReflection
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
open ShortMirror (Earn Cover)
variable {K S : Type} [Field K]

open ShortMirror (overhead)

lemma variable_scale {F : Filter (Obj K S → ℝ)} (law : Sheet F id)
    (a : (Obj K S → ℝ) → ℝ) (pos : ∀ᶠ q in F, 0 ≤ a q) :
    Sheet (F.map (fun q x => a q*q x)) id := by
  apply Sheet.mapped
  constructor
  · filter_upwards [law.zero] with q h
    simp only [id_eq] at h
    rw [h,mul_zero]
  · intro x
    filter_upwards [law.nonneg x,pos] with q n p
    exact mul_nonneg p n
  · intro x y hx hy
    filter_upwards [law.mul hx hy] with q h
    simp only [id_eq] at h
    rw [h,mul_add]
  intro x m hx c
  filter_upwards [law.tx hx c,pos] with q h p
  obtain ⟨y,mem,b⟩ := h
  exact ⟨y,mem,mul_le_mul_of_nonneg_left b p⟩

def Checks [DecidableEq S] (q : Obj K S → ℝ) (W D T : Obj K S)
    (i j : Plane → S) (A B : Finset (Finset Plane)) (M ε : ℝ) :=
  q T ≤ M+ε ∧ q D ≤ q W + ε ∧
    (∀ Z ∈ A, |width q (Z.image i) - Flat.width Z| ≤ ε) ∧
    (∀ Z ∈ B, |width q (Z.image j) - Flat.width Z| ≤ ε)

open FiniteMirror.SingleFlag
set_option maxHeartbeats 2100000 in
/-- A failed purchase fixes a finite nonempty family of tests at each
precision. The common bit in the obstruction keeps the anchor positive. -/
theorem approximate [Finite K] [DecidableEq S] {i j : Plane → S} {W D T : Obj K S}
    {s : Finset S} (o : s) {v : Plane} (A B : Finset (Finset Plane))
    (first : ∀ x : Slot A, i (place 0 v A x) ∈ s)
    (second : ∀ x : Slot B, j (place 0 v B x) ∈ s)
    (vw : Placed s W) (vd : Placed s D) (vtensor : Placed s T)
    (supply : Cover.{u} i j T s) (M : ℝ) (cut : ℕ)
    (nw : W ≠ 0) (res : D.Res W) (nu : T ≠ 0)
    (ha : 0 < dist 0 v)
    (eq : Obj.map i (Raw.edge K 0 v (Fin 2)).obj = Obj.map j (Raw.edge K 0 v (Fin 2)).obj)
    {ε : ℝ} (he : 0 < ε) (bad : ¬ Earn.{u} i j W D T M cut) :
    ∃ G : Filter (Obj K s → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ q in G, let g := project o
        Checks q (Obj.map g W) (Obj.map g D) (Obj.map g T) (g ∘ i) (g ∘ j) A B M ε := by
  let a := (Raw.edge K 0 v (Fin 2)).obj
  have na : a ≠ 0 := Raw.edge_ne _ _ _ _
  let C := overhead 0 v A
  let F := overhead 0 v B
  let R := dist 0 v
  -- Pay for the common bit before choosing n. H bounds the two page costs.
  obtain ⟨α,β,d,H,nα,nβ,fee,bit⟩ := supply
  let L := |C+F+H+d*M|
  have nr : 0 < R := ha
  obtain ⟨r,hr₀⟩ := SingleFlag.rounded (2*(L+2*R)/ε)
  let n := SingleFlag.above r + cut
  obtain ⟨s₀,hs⟩ := SingleFlag.rounded ((n*M+L+n*ε/2)/R)
  -- Truncate only after adding two. A negative target requires no separate construction.
  let m := ⌊s₀+2⌋₊
  obtain ⟨w,hw⟩ := SingleFlag.rounded (n*(M+ε)/ε)
  let k := SingleFlag.above w
  have large : cut < n := by unfold n SingleFlag.above; omega
  have hn : 0 < (n:ℝ) := by unfold n SingleFlag.above; positivity
  have hk : 0 < (k:ℝ) := by unfold k SingleFlag.above; positivity
  -- The remaining half of the tolerance pays the strict width error.
  let σ := min 1 (n*ε/(2*k))
  have pos : 0 < σ := by unfold σ; positivity
  have credit : k*σ ≤ n*ε/2 := by
    have l := (le_div_iff₀ (by positivity : (0:ℝ) < 2*k)).mp (min_le_right 1 (n*ε/(2*k)))
    unfold σ
    linarith only [l]
  have hm : n*M+L+n*ε/2 < m*R := by
    have lo : (s₀:ℝ)+2 < m+1 := by exact_mod_cast Nat.lt_floor_add_one (s₀+2)
    exact (div_lt_iff₀ nr).mp (by linarith only [hs.2,lo])
  have fine : n*(M+ε) < k*ε := (div_lt_iff₀ he).mp (SingleFlag.room hw)
  obtain ⟨x,y,nx,ny,vx,vy,c,left⟩ := displayed.{u} K ha A k i first
  obtain ⟨z,t,nz,nt,vz,vt,f,right⟩ := displayed.{u} K ha B k j second
  have strict : ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ q in G,
      J.score q y + J.score q t + J.score q α + J.score q β + d*M + n*M + k*σ <
        J.score q (x*a^m) + J.score q z := by
    intro Ω G J
    filter_upwards [fee J,c J,f J,J.score_edge 0 v,J.score_mul nx (pow_ne_zero m na),
      J.score_pow na m] with q fh c' f' edge prod pow
    change J.score q a = R at edge
    rw [prod,pow,edge]
    change J.score q y - J.score q x ≤ C at c'
    change J.score q t - J.score q z ≤ F at f'
    unfold L at hm
    linarith only [credit,c',f',fh,hm,le_abs_self (C+F+H+d*M)]
  have wire : Placed s (Obj.map i a) := by
    unfold a
    rw [← Raw.map_obj,Raw.map_edge]
    exact Placed.edge _ _ (first (.inl false)) (first (.inl true))
  obtain ⟨G,live,law,rows⟩ := (collect pos (min_le_left ..) nw (res.ne nw) nu
    (mul_ne_zero nx (pow_ne_zero m na)) ny nz nt o
    d nα nβ bit k n (Nat.cast_pos.mp hk) large
    (by rw [map_mul,map_pow]; exact ((vw.pow k).mul (vx.mul (wire.pow m))).mul vz)
    ((((vd.pow k).mul vy).mul vt).mul (vtensor.pow n)) strict).resolve_left bad
  let g := project o
  let v₀ := Obj.map (g ∘ i) a
  have pin : v₀ = (Raw.edge K ((g ∘ i) 0) ((g ∘ i) v) (Fin 2)).obj := by
    unfold v₀ a
    rw [← Obj.map_map, ← Raw.map_obj,Raw.map_edge,← Raw.map_obj,Raw.map_edge]
    rfl
  have pin' : v₀ = (Raw.edge K ((g ∘ j) 0) ((g ∘ j) v) (Fin 2)).obj := by
    unfold v₀ a
    rw [← Obj.map_map,eq,Obj.map_map,← Raw.map_obj,Raw.map_edge]
  have total : ∀ᶠ p in G,
      (k:ℝ)*(p (Obj.map g D) - p (Obj.map g W)) +
      (p (Obj.map (g ∘ i) y) - p (Obj.map (g ∘ i) x)) +
      (p (Obj.map (g ∘ j) t) - p (Obj.map (g ∘ j) z)) +
      (n:ℝ)*p (Obj.map g T) + 1 ≤ (m:ℝ)*p v₀ := by
    filter_upwards [rows,law.mul (show Obj.map (g ∘ i) x ≠ 0 by simpa using nx)
      (pow_ne_zero m (show v₀ ≠ 0 by simpa [v₀] using na)),law.pow v₀ m] with p h e l
    have h' := h.2
    simp only [id_eq] at e l
    simp only [map_mul,map_pow] at h'
    unfold v₀ g at *
    linarith only [h',e,l]
  have gain : ∀ᶠ p in G, 0 < (m:ℝ)*p v₀ := by
    filter_upwards [total,left law (g ∘ i),right law (g ∘ j),law.res (res.map g),
      law.nonneg (Obj.map g T)] with p h a b c e
    simp only [id_eq] at c e
    linarith only [h,a.1,b.1,mul_le_mul_of_nonneg_left c hk.le,mul_nonneg hn.le e]
  have active := gain.mono fun _ b => pos_of_mul_pos_right b (Nat.cast_nonneg _)
  have mp : 0 < m := by
    obtain ⟨p,h,a⟩ := (gain.and active).exists
    exact Nat.cast_pos.mp (pos_of_mul_pos_left h a.le)
  have stop : m*R < n*(M+ε) := by
    have low : (m:ℝ) ≤ (s₀:ℝ)+2 := by
      exact_mod_cast Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp mp : 1 ≤ s₀+2))
    have hi : 2*(L+2*R) < n*ε :=
      (div_lt_iff₀ he).mp ((SingleFlag.room hr₀).trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))
    linarith only [mul_le_mul_of_nonneg_right low nr.le,(lt_div_iff₀ nr).mp hs.1,hi]
  let rate (p : Obj K s → ℝ) := R / p v₀
  let q (p : Obj K s → ℝ) (x : Obj K s) := rate p * p x
  have nn : ∀ᶠ p in G, 0 ≤ rate p := active.mono (fun _ h => (div_pos nr h).le)
  have new : Sheet (G.map q) id := variable_scale law rate nn
  refine ⟨G.map q,(map_neBot_iff _).mpr live,new,eventually_map.mpr ?_⟩
  filter_upwards [total,active,nn,eventually_map.mp (left new (g ∘ i)),
    eventually_map.mp (right new (g ∘ j)),eventually_map.mp (new.res (res.map g)),
    eventually_map.mp (new.nonneg (Obj.map g T))] with p hr hw nn l r diff u
  have qi : q p v₀ = R := div_mul_cancel₀ R hw.ne'
  have q₀ : distTable (q p) ((g ∘ i) 0) ((g ∘ i) v) = R := by rwa [distTable,← pin]
  have qj : distTable (q p) ((g ∘ j) 0) ((g ∘ j) v) = R := by rwa [distTable,← pin']
  have cost : (k:ℝ)*(q p (Obj.map g D) - q p (Obj.map g W)) +
      (q p (Obj.map (g ∘ i) y)-q p (Obj.map (g ∘ i) x)) +
      (q p (Obj.map (g ∘ j) t)-q p (Obj.map (g ∘ j) z)) +
      (n:ℝ)*q p (Obj.map g T) < n*(M+ε) := by
    apply lt_of_le_of_lt _ stop
    conv_rhs => rw [← qi]
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hr nn,nn]
  simp only [id_eq] at diff u
  change Checks (q p) (Obj.map g W) (Obj.map g D) (Obj.map g T) (g ∘ i) (g ∘ j) A B M ε
  have vn := mul_le_mul_of_nonneg_left diff hk.le
  have un := mul_nonneg hn.le u
  refine ⟨(mul_le_mul_iff_right₀ hn).mp ?_,(mul_le_mul_iff_right₀ hk).mp ?_,
    fun x hx => (mul_le_mul_iff_right₀ hk).mp ?_,fun y hy => (mul_le_mul_iff_right₀ hk).mp ?_⟩
  · linarith only [cost,l.1,r.1,vn]
  · linarith only [cost,l.1,r.1,un,fine]
  · linarith only [cost,r.1,un,vn,fine,l.2 q₀ x hx]
  · linarith only [cost,l.1,un,vn,fine,r.2 qj y hy]

end FiniteReflection
