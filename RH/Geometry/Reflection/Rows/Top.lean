import RH.Geometry.Reflection.Rows.Split
import RH.Geometry.Reflection.Rows.EarnTri
import RH.Geometry.Reflection.Lanes.IceRows
import RH.Geometry.Reflection.Lanes.GateCenter
import RH.Digits.Recovery.Geometry.Mirror
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.GCDMonoid.Finset
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror TensorRate
open PriceDescent.Window Filter Topology Real
open scoped Classical
noncomputable section
namespace FiniteReflection
open AffineRows LocalMirror.IceLane

open Twist Resonance

/-- A finite set of sites K₁ may have any shape. The same length
works for all planar readings. -/
theorem full_bound {q : ℕ} [Fact q.Prime] {K₁ S : Finset Plane} [Nonempty ↥K₁]
    (cat : Vertical.Curvature (ZMod q))
    (h : Controls S) (hc : FiniteMirror.Contacts S) {M : ℝ}
    (gap : M < Flat.width (insert reflected K₁) * bits (ZMod q)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G (ZMod q)), ∀ᶠ a in G,
        n*M + Flat.width S * bits (Equiv.Perm (Fin n)) <
        J.score a (rawAfter q n S K₁ revealSite).obj := by
  have : Nonempty ↥S := ⟨⟨0,hc.1⟩⟩
  have pos : 0 < bits (ZMod q) := by
    rw [bits,Real.logb,Nat.card_zmod]
    exact div_pos (pos_log_q (q:=q)) (Real.log_pos (by norm_num))
  have hb : revealSite ∉ S := fun hx => by
    have := h.lower _ hx
    norm_num [revealSite] at this
  obtain ⟨σ,pos,small,x,y,z,t,nx,ny,nz,nt,a,b,ha,_,ro,profit⟩ :=
    earn_reflected.{u} hc pos gap
  obtain ⟨s,hs,j,v,P,Q,ns,ri,surplus⟩ := rows.{u} cat h (M:=1-σ/4)
    (by linarith) (by linarith) ⌊(4*a+8 : ℝ)/σ⌋₊
  let N := sampleLength v (Nat.card (Word j))
  have posN : 0 < N := Nat.mul_pos Nat.card_pos Nat.card_pos
  refine ⟨N,posN,?_⟩
  intro n hp hkn Ω G J
  have room : 4*a+8 < s*σ :=
    (div_lt_iff₀ pos).mp (Nat.lt_of_floor_lt hs)
  let U := (Raw.label (ZMod q) (sites K₁ S) (ZMod q)).obj
  have hi : ∀ᶠ u in G, (N:ℝ)*M < LocalMirror.IceLane.cost J u (full (Fin N)) U := by
    filter_upwards [wire_budget J posN nx ny nz nt ro (profit J),
      wire_target J h.tip_notMem hc.1 ha v ns ri pos small room (surplus J)]
        with c cost lower
    apply (lt_div_iff₀' (Nat.cast_pos (α:=ℝ) |>.mpr posN)).mp
    change M < perLane J c N U
    by_contra! low
    unfold U at low
    linarith only [cost,lower,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg b)]
  have above := LocalMirror.IceLane.at_multiple J U hi n hp hkn
  filter_upwards [above, LocalMirror.IceLane.cost_eq J (full (Fin n))
    (Raw.label_ne (ZMod q) (sites K₁ S) (ZMod q))] with u p eq
  have h₀ := (lt_div_iff₀' (Nat.cast_pos.mpr hp)).mp p
  unfold U sites at h₀
  unfold sites at eq
  rw [eq, twist_mirror _ _ hb] at h₀
  linarith only [h₀]

theorem paid_multiple (q : ℕ) [Fact q.Prime] {T w : ℝ} {K₁ S : Finset Plane}
    (cat : Vertical.Curvature (ZMod q))
    (h : MirrorData T w K₁ S) (hc : FiniteMirror.Contacts S) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ {Ω : Type u} {G : Filter Ω} (J : Ice G (ZMod q)), ∀ᶠ a in G,
        mirrorPrice q n S T w (3/(4*T)) / Real.log 2 ≤ J.score a (rawAfter q n S K₁ revealSite).obj := by
  have : Nonempty ↥K₁ := ⟨⟨0,h.origin⟩⟩
  have tpos : 0 < T := zero_lt_one.trans_le h.one_le
  have bq : bits (ZMod q) = Real.log q / Real.log 2 := by
    rw [bits, Real.logb, Nat.card_zmod]
  have bp : 0 < bits (ZMod q) := by
    rw [bq]
    exact div_pos (pos_log_q (q := q)) (Real.log_pos (by norm_num))
  let M := (Flat.width (mirrorTriangle T w)-3/(4*T))*bits (ZMod q)
  have gap : M < Flat.width (insert reflected K₁) * bits (ZMod q) :=
    mul_lt_mul_of_pos_right ((sub_lt_self _ (by positivity)).trans_le (in_hull h)) bp
  obtain ⟨k,hkpos,paid⟩ := full_bound.{u} cat (h.controls hc.1) hc gap
  refine ⟨k,hkpos,?_⟩
  intro n hp hkn Ω G J
  have e : mirrorPrice q n S T w (3/(4*T)) / Real.log 2 =
      n*M + Flat.width S * bits (Equiv.Perm (Fin n)) := by
    rw [mirrorPrice]
    unfold M
    rw [bq]
    unfold bits Real.logb
    simp only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    ring
  rw [e]
  exact (paid n hp hkn J).mono fun _ p => p.le

end FiniteReflection

namespace FiniteReflection
variable {K : Type} [Field K]

open Resonance

theorem mirror_length {Ω : Type u} (q : ℕ) [Fact q.Prime] {T w : ℝ} {K₁ S : Finset Plane}
    (cat : Vertical.Curvature (ZMod q))
    (h : MirrorData T w K₁ S) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, 0 < n → N ∣ n →
      ∀ {G : Filter Ω} (J : Ice G (ZMod q)), ∀ᶠ u in G,
      mirrorPrice q n S T w (3/(4*T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy revealSite permuted) u := by
  obtain ⟨U,sub,h',hc⟩ := FiniteMirror.extend h
  obtain ⟨N,hn,valid⟩ := paid_multiple.{u} q cat h' hc
  refine ⟨N,hn,fun n hp div G J => ?_⟩
  have : Nonempty ↥(S ∪ U) := ⟨⟨0,hc.1⟩⟩
  have hk := h'.origin
  have hb : revealSite ∉ S ∪ U := fun hx => by
    have := h'.lower _ hx
    norm_num [revealSite] at this
  have width : Flat.width (S ∪ U) = Flat.width S := by
    rw [← Cell.width_hull_of_zero_mem hc.1]
    apply Cell.width_of_convexHull
    rw [Cell.coe_hull, Finset.coe_union]
    exact le_antisymm
      (convexHull_mono (Set.subset_union_left.trans (Set.subset_insert ..)))
      (convexHull_min (Set.insert_subset (FiniteMirror.shared h)
        (Set.union_subset (subset_convexHull ℝ _) sub)) (convex_convexHull ..))
  filter_upwards [valid n hp div J,
    J.center_new (n:=n) (subset_convexHull ℝ _ hc.1) hk hb,
    J.center_inside (n:=n) (K:=K₁) sub (View.copy revealSite permuted)] with u h₀ h₁ h₂
  rwa [h₁,div_le_div_iff_of_pos_right Ice.logTwo,h₂,mirrorPrice,width] at h₀
end FiniteReflection
