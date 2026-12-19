import RH.Prices.Interpolate.Alignment
import RH.Geometry.Reflection.Comparisons.FitCoupons
import RH.Tensor.Edges.OneBit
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

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- Every obstruction to paying one bit per block yields, for every
finite request, a score gap of at least one on the same row. -/
theorem power_or_gap [Fintype S] [Nonempty S] [Finite K] {x y : Obj K S}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (∃ n : ℕ, 0 < n ∧ ((coin K S * y)^n).Res (x ^ n)) ∨
    ∃ G : Filter (Obj K S → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ q in G, q (coin K S) = 1 ∧ q y + 1 ≤ q x := by
  by_cases h : Bought (Menu.single y hy) 1 x
  · left
    obtain ⟨k,span⟩ := h
    have nf : ¬NumberField K := fun _ => not_finite K
    rw [one_mul,Menu.coe_single,Set.singleton_pow,Set.singleton_mul_singleton] at span
    obtain ⟨t,rfl⟩ := x.exists_rep
    obtain ⟨n,pos,pick⟩ := shared_sum nf t (k+1) (y^(k+1) * coin K S^k) span
    refine ⟨(k+1)*n,Nat.mul_pos (Nat.succ_pos _) pos,?_⟩
    rw [show (coin K S*y)^((k+1)*n) = (y^(k+1) * coin K S^k)^n * coin K S^n by
      rw [pow_mul,mul_pow,pow_succ (coin K S),← mul_pow]; ac_rfl]
    exact pick
  right
  obtain ⟨G,live,law,rows⟩ := Unfixed.normalized hx _ _ h
  exact ⟨G,live,law,rows.mono fun q b => ⟨b.1,by simpa using b.2 y rfl hy⟩⟩

lemma triple {F : Filter (Obj K S → ℝ)} (law : Sheet F id) {a b c : Obj K S}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (k : ℕ) :
    ∀ᶠ q in F, q (a^k*b*c) = (k:ℝ)*q a + q b + q c := by
  filter_upwards [law.pow a k,law.mul (pow_ne_zero k ha) hb,
    law.mul (mul_ne_zero (pow_ne_zero k ha) hb) hc] with q e r h
  simp only [id_eq] at *
  rw [h,r,e]

variable {i j : Plane → S} {W D T : Obj K S} {M σ : ℝ} {cut : ℕ}

set_option maxHeartbeats 1200000 in
/-- Each copy comes with one shared bit. Its price is already included in
the strict physical comparison, so the spectral test uses the original tensors. -/
theorem collect [Finite K] [DecidableEq S]
    (sp : 0 < σ) (sm : σ ≤ 1) (nw : W ≠ 0) (nd : D ≠ 0) (nu : T ≠ 0)
    {x y z t : Obj K Plane} (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nt : t ≠ 0)
    {s : Finset S} (o : s) {a b : Obj K Plane} (d : ℕ) (na : a ≠ 0) (nb : b ≠ 0)
    (ha : (Obj.map i a * Obj.map j b * T^d).Res (Raw.label K (Subtype.val : s → S) (Fin 2)).obj)
    (k n : ℕ) (hk : 0 < k) (hn : cut < n)
    (va : Placed s (W^k * Obj.map i x * Obj.map j z))
    (vb : Placed s (D^k * Obj.map i y * Obj.map j t * T^n))
    (strict : ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G K), ∀ᶠ u in G,
      J.score u y + J.score u t + J.score u a + J.score u b + d*M + n*M + k*σ <
        J.score u x + J.score u z)
    :
    Earn.{u} i j W D T M cut ∨
    ∃ G : Filter (Obj K s → ℝ), G.NeBot ∧ Sheet G id ∧
      ∀ᶠ q in G, let g := project o
        q (coin K s) = 1 ∧
        (k:ℝ)*q (Obj.map g D) + q (Obj.map (g ∘ i) y) +
          q (Obj.map (g ∘ j) t) + (n:ℝ)*q (Obj.map g T) + 1 ≤
        (k:ℝ)*q (Obj.map g W) + q (Obj.map (g ∘ i) x) + q (Obj.map (g ∘ j) z) := by
  let A := W^k * Obj.map i x * Obj.map j z
  let B := D^k * Obj.map i y * Obj.map j t * T^n
  have nB : B ≠ 0 := by simp [B,nd,ny,nt,nu]
  have : Nonempty ↥s := ⟨o⟩
  let g := project o
  have lift (x : Obj K S) (h : Placed s x) : Obj.map (Subtype.val : s → S) (Obj.map g x) = x := by
    obtain ⟨u,rfl⟩ := h
    have eq : g ∘ (Subtype.val : s → S) = id := funext fun x => by simp [g,project]
    apply congrArg (Obj.map (Subtype.val : s → S))
    rw [Obj.map_map,eq,Obj.map_id]
  have keepA := lift A va
  have keepB := lift B vb
  have nA : A ≠ 0 := by simp [A,nw,nx,nz]
  rcases power_or_gap (x:=Obj.map g A) (y:=Obj.map g B)
      (by simpa using nA) (by simpa using nB) with ⟨l,hl,fit⟩|⟨G,live,law,rows⟩
  case inr =>
    right
    refine ⟨G,live,law,?_⟩
    have wa : Obj.map g W ≠ 0 := by simpa using nw
    have wb : Obj.map g D ≠ 0 := by simpa using nd
    have xa : Obj.map (g ∘ i) x ≠ 0 := by simpa using nx
    have xb : Obj.map (g ∘ i) y ≠ 0 := by simpa using ny
    have za : Obj.map (g ∘ j) z ≠ 0 := by simpa using nz
    have zb : Obj.map (g ∘ j) t ≠ 0 := by simpa using nt
    have pay := law.mul (mul_ne_zero (mul_ne_zero (pow_ne_zero k wb) xb) zb)
      (pow_ne_zero n (show Obj.map g T ≠ 0 by simpa using nu))
    filter_upwards [rows,triple law wa xa za k,triple law wb xb zb k,pay,law.pow (Obj.map g T) n]
      with q b e r s v
    simp only [id_eq] at s v
    simp only [A,B,map_mul,map_pow,Obj.map_map] at b
    rw [s,e,r,v] at b
    exact b
  left
  have eq : Obj.map (Subtype.val : s → S) (coin K s) =
      (Raw.label K (Subtype.val : s → S) (Fin 2)).obj :=
    (Raw.map_obj ..).symm.trans (congrArg Raw.obj (Raw.map_label ..))
  have back := fit.map Subtype.val
  rw [map_pow,map_mul,eq,keepB,map_pow,keepA] at back
  have r' := ((ha.mul (.refl _)).pow l).trans back
  refine ⟨σ,sp,sm,x^l,(a*y)^l,z^l,(b*t)^l,
    pow_ne_zero _ nx,pow_ne_zero _ (mul_ne_zero na ny),
    pow_ne_zero _ nz,pow_ne_zero _ (mul_ne_zero nb nt),
    k*l,(d+n)*l,Nat.mul_pos hk hl,
    hn.trans_le <| (Nat.le_add_left n d).trans (Nat.le_mul_of_pos_right _ hl),?_,?_⟩
  · simp only [A,B,map_pow,map_mul,pow_add,pow_mul,mul_pow] at r' ⊢
    simpa only [mul_assoc,mul_comm,mul_left_comm] using r'
  intro Ω G J
  filter_upwards [strict J,J.score_pow nx l,J.score_pow nz l,
    J.score_pow (mul_ne_zero na ny) l,J.score_pow (mul_ne_zero nb nt) l,
    J.score_mul na ny,J.score_mul nb nt] with q strict₀ xe ze ye te ay bt
  rw [xe,ze,ye,te,ay,bt]
  simp only [Nat.cast_mul,Nat.cast_add]
  linarith only [mul_lt_mul_of_pos_left strict₀ (Nat.cast_pos.mpr hl : 0 < (l:ℝ))]


end FiniteReflection
