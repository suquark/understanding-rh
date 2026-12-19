module
public import RH.Supplement.Places.Projection.DemandSample
public import RH.Digits.Residues.Access.DemandHom
public import RH.Bounds.Assembly.DemandPocket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A supplementary request may prescribe rational dilations of all
residue sites. At a scale where the changes from one level to the next
are small for the whole requested list, the corrected prices satisfy
the halving equation. Convexity then gives every dilation.
The ordinary prime estimate needs only the unscaled residue tests. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Patch
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open PriceDescent PriceDescent.Window Filter
open scoped Classical

variable {k : Type} [Field k] {Ω : Type*} {G : Filter Ω}
    {A : Ω → Live k Plane → ℝ}
lemma double {x y : Live k Plane} (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in G, |A u x - 2 * A u y| ≤ δ) :
    ∀ᶠ z in closeRows G A, z.2 x = 2 * z.2 y := by
  refine (settled G A).eq (f:=.var x) (g:=.mul 2 (.var y)) ?_
  intro δ hd
  have e := div_pos hd (by norm_num : (0:ℝ)<4)
  filter_upwards [over.eventually (h _ e),close e] with z a c
  change |z.2 x-2*z.2 y| ≤ δ
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp (c x),abs_le.mp (c y)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Patch

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k S : Type} [Field k] {v : AbsoluteValue k ℝ} 
    {W : Finset S → ℝ} {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k S → ℝ}
namespace Dyad
open Heat
variable (r : Family G (trivAV k) (id : Plane → Plane))

variable {Y : Type} [Finite Y]
variable (close : Patch.Settled G r.val)
include close
lemma upper_one (L : Layout Plane Y) (T : Y → k) (ne : T ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ u in G, r.real (L.map (t • ·)) T u ≤ t * r.real L T u := by
  filter_upwards [r.collapsed L T ne (fun _ => trivAV_le_one _),r.convex close L T ne 0 id ht]
    with u z a
  rw [smul_zero,zero_add,Layout.map_id] at a
  exact a.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ht.2) z))

def Halves : Prop := ∀ x, ∀ᶠ u in G, r.val u x = 2 * r.val u (send ((1/2:ℝ) • ·) x)

variable (fix : Halves r)
include fix

lemma one (L : Layout Plane Y) (T : Y → k) (ne : T ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ u in G, r.real (L.map (t • ·)) T u = t * r.real L T u := by
  have hs : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have mid : (1-(1/2:ℝ)) • (t • · : Plane → Plane) +
      (1/2:ℝ) • ((1-t) • · : Plane → Plane) = ((1/2:ℝ) • ·) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply]
    module
  have half' : ∀ᶠ u in G, r.real L T u = 2 * r.real (L.map ((1/2:ℝ) • ·)) T u := by
    simp only [r.on_live _ _ ne]
    exact fix (Live.of L T ne)
  filter_upwards [half',upper_one r close L T ne ht,upper_one r close L T ne hs,
    r.convex close L T ne (t • ·) ((1-t) • ·) (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc 0 1)]
    with u half' a b g
  rw [mid] at g
  exact le_antisymm a (by linarith only [half',b,g])

lemma all (L : Layout Plane Y) (T : Y → k) (ne : T ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ u in G, r.real (L.map (t • ·)) T u = t * r.real L T u := by
  rcases le_total t 1 with a|b
  · exact one r close fix L T ne ⟨ht.le,a⟩
  filter_upwards [one r close fix (L.map (t • ·)) T ne ⟨(inv_pos.mpr ht).le,inv_le_one_of_one_le₀ b⟩]
    with u h
  have id' : ((t⁻¹ • · : Plane → Plane) ∘ (t • ·)) = id := by
    funext x; simp [smul_smul,ht.ne']
  rw [←Layout.map_comp,id',Layout.map_id] at h
  rw [h,mul_inv_cancel_left₀ ht.ne']

end Dyad

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window

open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Envelope.Unified.Ceiling
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit
open Window
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {X Y : Type} [Finite X] [Finite Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U : X → 𝓞 ℚ} {δ : ℝ}
namespace Sheet
variable (b : Sheet K p)

lemma hot (n : ℕ) (L : Layout Plane X) (T : X → 𝓞 ℚ) (nt : T ≠ 0) (u) :
    b.pay n L T u = (2:ℝ)^n*b.base.real (L.map (a n • ·)) (b.j ∘ T) u := by
  rw [pay,(b.heat n).on_live _ _ (faithful b.j nt),
    b.base.on_live _ _ (faithful b.j nt)]
  rfl

lemma follow (n : ℕ) (L : Layout Plane X) (T : X → 𝓞 ℚ) (nt : T ≠ 0) (u) :
    b.pay (n+1) L T u = 2*b.pay n (L.map ((1/2:ℝ) • ·)) T u := by
  rw [b.hot _ _ _ nt,b.hot _ _ _ nt,← Layout.map_comp, ← mul_assoc,pow_succ']
  congr 3
  funext y
  simp [a,pow_succ',mul_inv_rev,smul_smul]

lemma descending (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) (hd : 0 < δ) :
    ∀ᶠ u in Probe.series b.Z, b.pay (n+1) L T u ≤ b.pay n L T u + δ := by
  have ok i := Heat.heated b.v.val.isNonarchimedean
    (show (0:ℝ) < 2^n by positivity) (integral b.j b.v (T i))
  have h := (b.heat n).integral (L.map ((1/2:ℝ) • ·)) (b.j ∘ T)
    (faithful b.j nt) ok (by norm_num : (0:ℝ) < 1/2) (by norm_num) (half_pos hd)
  have eq : (L.map ((1/2:ℝ) • ·)).map ((1/2:ℝ)⁻¹ • ·) = L := by
    rw [← Layout.map_comp]
    have id' : (((1/2:ℝ)⁻¹ • · : Plane → Plane) ∘ ((1/2:ℝ) • ·)) = id := by
      funext x; simp [smul_smul]
    rw [id',Layout.map_id]
  filter_upwards [h] with u h
  rw [eq] at h
  rw [b.follow _ _ _ nt]
  unfold pay
  linarith only [h]

open Replay.Thin

lemma top (n : ℕ) (L : Layout Plane X) (nt : T ≠ 0) :
    ∀ᶠ u in Probe.series b.Z, b.pay n L T u ≤ area L + 1 := by
  simpa only [mul_zero,add_zero] using b.height n L nt (c:=0) (fun i => by
    rw [exp_zero]; exact integral b.j b.v (T i)) zero_lt_one

lemma next (n : ℕ) (u) (x : Live (ZMod p) Plane) :
    b.price (n+1) u x = 2*b.price n u (Heat.send ((1/2:ℝ) • ·) x) := by
  obtain ⟨r,nz,rfl⟩ := Live.exists_raw x
  rw [b.price_of _ _ nz, b.follow _ _ _ (b.rep_ne nz)]
  exact (congrArg (2 * ·) (b.price_of n u (L:=r.lay.map ((1/2:ℝ) • ·)) nz)).symm

def ladder : Patch.Ladder b.source (Live (ZMod p) Plane) where
  val k z := b.price (z.1+k) z.2
  cap x := area (Live.exists_raw x).choose.lay + 1
  high x := by
    have hr := (Live.exists_raw x).choose_spec
    generalize (Live.exists_raw x).choose = r at hr ⊢
    obtain ⟨nz,rfl⟩ := hr
    simp only [source,eventually_bind,eventually_map,b.price_of]
    exact .of_forall fun n => b.top _ _ (b.rep_ne nz)
  low k x := by
    obtain ⟨r,nz,rfl⟩ := Live.exists_raw x
    simp only [source,eventually_bind,eventually_map,b.price_of]
    exact .of_forall fun n => b.lower _ _ (by rwa [read_vec])
  step := by
    intro k x δ hd
    obtain ⟨r,nz,rfl⟩ := Live.exists_raw x
    simp only [source,eventually_bind,eventually_map,b.price_of]
    exact .of_forall fun n => b.descending _ _ (b.rep_ne nz) hd

lemma ask {P : ℕ → (ℕ × Unified.Row K) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z, P n u) :
    ∀ᶠ z in b.ladder.samples, P (z.1.1+z.2) z.1.2 := by
  apply b.ladder.each
  intro k
  simp only [source,eventually_bind,eventually_map]
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨m,fun n h => hm _ (h.trans (Nat.le_add_right n k))⟩

abbrev dilationRows := Patch.closeRows b.ladder.samples b.ladder.measured

private theorem outside {Ω : Type*} (G : Filter Ω) :
    Filter.map Prod.snd ((atTop : Filter ℕ).bind (fun n =>
      G.map (fun t => (n,t)))) = G := by
  apply Filter.ext
  intro s
  change (∀ᶠ z in (atTop : Filter ℕ).bind (fun n =>
      G.map (fun t => (n,t))), z.2 ∈ s) ↔ (∀ᶠ u in G, u ∈ s)
  simp only [eventually_bind,eventually_map]
  exact ⟨fun h => h.exists.choose_spec,fun h => Eventually.of_forall fun _ => h⟩

private theorem carry {I Ω : Type*} {G : Filter Ω} (l : Patch.Ladder G I) :
    Filter.map (fun z => z.1.1) (Patch.closeRows l.samples l.measured) = G := by
  change Filter.map (Prod.fst ∘ Prod.fst) _ = _
  rw [← Filter.map_map,Patch.projection_eq,l.projection]

lemma recoverOld : Filter.map (fun z => z.1.1.2.2) b.dilationRows = plus b.Z := by
  have orig : Filter.map Prod.snd b.source = Probe.series b.Z := outside _
  change Filter.map (Prod.snd ∘ Prod.snd ∘ (fun z => z.1.1)) b.dilationRows = _
  rw [← Filter.map_map,← Filter.map_map,carry,orig,Probe.forget]

lemma inSample {P : (Live (ZMod p) Plane → ℝ) → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ᶠ u in Probe.series b.Z, P (b.price n u)) :
    ∀ᶠ z in b.ladder.samples, P (b.ladder.measured z) :=
  b.ask (P:=fun n u => P (b.price n u)) h

lemma sampleRule : Local b.dilationRows Flat.width (trivAV (ZMod p)) Prod.snd := by
  refine Patch.local_rows _ _ ?_ ?_ ?_
  · intro x y δ hd
    exact b.inSample (P:=fun w => |w (x*y) - (w x + w y)| ≤ δ) (b.times x y hd)
  · intro x y law δ hd
    exact b.inSample (P:=fun w => w y ≤ w x + δ) (b.respect law hd)
  · intro x y z c law δ hd
    exact b.inSample (P:=fun w => w x ≤ max (w y) (w z) + c + δ) (b.binary law hd)

lemma atHalf (x : Live (ZMod p) Plane) :
    ∀ᶠ z in b.dilationRows, z.2 x = 2 * z.2 (Heat.send ((1/2:ℝ) • ·) x) := by
  let m := b.ladder
  let y := Heat.send ((1/2:ℝ) • ·) x
  refine Patch.double ?_
  intro δ hd
  filter_upwards [m.close x hd] with z h
  have eq : m.val (z.2+1) z.1 x = 2 * m.measured z y := b.next (z.1.1+z.2) _ _
  rwa [eq] at h

lemma belowOld (nz : b.ρ ∘ T ≠ 0) (hd : 0 < δ) :
    ∀ᶠ z in b.dilationRows, z.2 (Live.of L (b.ρ ∘ T) nz) ≤
      z.1.1.2.2.H (ticket L (b.j ∘ T)) + δ := by
  have e := div_pos hd (by norm_num : (0:ℝ)<3)
  let x := Live.of L (b.ρ ∘ T) nz
  have cmp : ∀ᶠ z in b.ladder.samples, b.ladder.measured z x ≤
      z.1.2.2.H (ticket L (b.j ∘ T)) + δ/3 + δ/3 := by
    apply b.ask (P:=fun n u => b.price n u x ≤ u.2.H (ticket L (b.j ∘ T)) + δ/3 + δ/3)
    filter_upwards [b.alongside (L:=L) nz rfl e] with n h
    filter_upwards [h,b.original n L (b.lifted nz) e] with u a h
    exact (sub_le_iff_le_add'.mp (abs_le.mp a).2).trans (add_le_add h le_rfl)
  filter_upwards [Patch.over.eventually cmp,Patch.close e] with z h c
  linarith only [h,(abs_le.mp (c x)).2]

def dilationFamily : Family b.dilationRows (trivAV (ZMod p)) (id : Plane → Plane) := by
  refine b.sampleRule.calibrated b.base.bounds.nn ?_
  intro x y A _ _ δ hd
  suffices ∀ᶠ z in b.dilationRows, z.2 (link (ZMod p) x y A) = dist x y * log (Nat.card A) by
    filter_upwards [this] with z hz
    rw [hz,sub_self,abs_zero]
    exact hd.le
  apply Patch.same_price
  intro δ hd
  apply b.inSample (P:=fun t => |t (link (ZMod p) x y A) - dist x y * log (Nat.card A)| ≤ δ)
  refine .of_forall fun n => ?_
  have same : b.j ∘ rep ∘ wire A (ZMod p) = wire A K := by
    ext i; simp only [Function.comp_apply,wire]; split <;> simp
  filter_upwards [(b.heat n).channelNear x y A _ hd] with u h
  change |b.price n u (Live.of (Layout.wire x y A) _ (wires_ne (ZMod p) A)) - _| ≤ _
  rw [b.price_of,pay,same,(b.heat n).on_live _ _ (wires_ne K A)]
  exact h


def scaledResidue : Ice b.dilationRows (ZMod p) where
  toFamily := b.dilationFamily
  closed := Patch.settled _ _

def scaledPair : Thermal.Witness.Paired b.Z b.j b.ρ b.dilationRows where
  old z := z.1.1.2.2
  recover := b.recoverOld
  sheet := b.scaledResidue
  under _ _ nz _ hd := b.belowOld nz hd

lemma scaledRead (L : Layout Plane Y) (T : Y → ZMod p) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ u in b.dilationRows, read (b.scaledResidue.val u) (L.map (t • ·)) T =
      scaleBot t (read (b.scaledResidue.val u) L T) := by
  by_cases h : T = 0
  · exact Eventually.of_forall fun _ => by simp [h,scaleBot]
  filter_upwards [Dyad.all b.dilationFamily b.scaledResidue.closed b.atHalf L T h ht] with u g
  rw [read_of _ h, read_of _ h]
  rw [Family.on_live _ _ _ h, Family.on_live _ _ _ h] at g
  change (↑(b.dilationFamily.val u (Live.of (L.map (t • ·)) T h)) : WithBot ℝ) = ↑(t * b.dilationFamily.val u (Live.of L T h))
  rw [g]

end Sheet
end Certified.RationalRead.LocalBound.FiniteDemand.Visit
end
