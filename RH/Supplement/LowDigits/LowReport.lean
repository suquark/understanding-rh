module
import Mathlib.Tactic.Linarith
public import RH.Supplement.LowDigits.LowList
public import RH.Supplement.Bounds.Demand.LowDepth
public import RH.Bounds.Upper.ChillFull
public import RH.Prices.Places.Joint.JointGround

/-! Every location of the dyadically rescaled table is obtained from
one rational sample array. All primes use the same positions. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Certified.RationalRead.LocalBound.FiniteDemand.Visit
namespace ExactPrice.Offset.Low
variable {k r : ℕ}

def display (h : k ≤ r) (q : Fin k → Grid) : Finset Grid :=
  insert 0 (Finset.univ.image (column h q))

def down (h : k ≤ r) (q : Fin k → Grid) (m : ℕ) (i : Fin k) (d : Fin 2) :=
  (column h q i d) / (2:ℚ)^m

noncomputable section
open scoped Classical

variable (h : k ≤ r) {x : Fin k → Plane} {q : Fin k → Grid}
    (ok : ∀ i d, |(q i d:ℝ) - x i d| ≤ 1 / (level r (r+1)+1:ℝ))

include ok in
theorem coordinates (m : ℕ) :
    Survey.site ∘ down h q m = (Visit.a m • · : Plane → Plane) ∘ move (index r q) ∘ x := by
  funext i
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,
    ← definitive h ok i]
  ext d
  change ((down h q m i d:ℚ):ℝ) = Visit.a m * (column h q i d:ℝ)
  simp [down,Visit.a,div_eq_mul_inv,mul_comm]

variable {K : Subfield ℂ} [NumberField K] {X : Type} [Finite X]
    (L : Layout (Fin k) X) {p : ℕ} [Fact p.Prime] (S : Visit.Sheet K p)

def points (h : k ≤ r) (q : Fin k → Grid) := Survey.site ∘ column h q

theorem applicable (h : k ≤ r) (q : Fin k → Grid)
    {T U : X → 𝓞 ℚ} (nz : S.ρ ∘ U ≠ 0) (eq : S.ρ ∘ T = S.ρ ∘ U)
    (b : ℕ) {m : ℕ} (hm : Budget.depth (display h q) b (Nat.card X) ≤ m) :
    ∀ᶠ u in Probe.series S.Z, S.pay m (L.map (points h q)) T u ≤
      S.pay m (L.map (points h q)) U u + ε b := by
  have sub : (L.map (points h q)).supp ⊆ (display h q).image Survey.site := by
    rw [Layout.supp_map]
    rintro y ⟨i,_,rfl⟩
    exact Finset.mem_image.mpr ⟨column h q i,Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)),rfl⟩
  have big := Budget.remainder _ _ sub b hm
  have le : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num)
    (by exact_mod_cast (Fact.out : p.Prime).two_le)
  exact S.compare_at ((Finset.insert_nonempty _ _).image _) sub nz eq (Nat.succ_pos _)
    (by unfold ε; positivity) (Budget.bit_cost _ b le_rfl)
    (big.trans_le (mul_le_mul_of_nonneg_left le (by positivity)))

include h ok in
theorem move_error {T : X → 𝓞 ℚ} (nt : T ≠ 0) {d : ℕ} (hr : MeshBudget.depth (Nat.card X) d ≤ r)
    (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in Probe.series S.Z, |S.pay m (L.map x) T u - S.pay m (L.map (points h q)) T u| ≤
      ε d + δ := by
  have near (i : Fin k) (_ : i ∈ L.supp) : dist (x i) (points h q i) ≤ ε r := by
    change dist (x i) (Survey.site (column h q i)) ≤ _
    rw [definitive h ok]
    simpa only [index,depth] using bound (index r q) (x i)
  filter_upwards [(S.heat m).move_le L _ (Visit.faithful S.j nt) x (points h q) near hd] with u h
  exact h.trans (add_le_add (MeshBudget.cost hr) le_rfl)

open OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Named.Joint

lemma read_down (h : k ≤ r) (q : Fin k → Grid) (m n : ℕ)
    (hn : ∀ i, coordinateLevel (down h q m i) ≤ n+1) (u : Unified.Row K)
    {T : X → 𝓞 ℚ} (nt : T ≠ 0) :
    S.pay m (L.map (points h q)) T (period n,u) =
      (2:ℝ)^m * u.P S.job S.v
        (ticket (L.map (Survey.site ∘ down h q m)) (S.j ∘ T)) := by
  have e : stepTo (period n) ∘ (Visit.a m • · : Plane → Plane) ∘ points h q =
      Survey.site ∘ down h q m := by
    funext i
    have d : Visit.a m • points h q i = Survey.site (down h q m i) := by
      ext j
      change Visit.a m * (column h q i j:ℝ) = ((down h q m i j:ℚ):ℝ)
      simp [down,Visit.a,div_eq_mul_inv,mul_comm]
    rw [Function.comp_apply,Function.comp_apply,d]
    exact retained (hn i)
  rw [Visit.Sheet.pay,(S.heat m).on_live _ _ (Visit.faithful S.j nt)]
  change (2:ℝ)^m * u.P S.job S.v (ticket (((L.map (points h q)).map (Visit.a m • ·)).map
      (stepTo (period n))) (S.j ∘ T)) = _
  rw [← Layout.map_comp,← Layout.map_comp,Function.comp_assoc,e]
/-- The integer index is needed only in the argument that identifies the
two readings. The finite request uses the displayed coordinates directly. -/
def chargeAt (h : k ≤ r) (q : Fin k → Grid) (m : ℕ) (T : X → 𝓞 ℚ) (u : Unified.Row K) :=
  (2:ℝ)^m * u.P S.job S.v (ticket (L.map (Survey.site ∘ down h q m)) (S.j ∘ T))

lemma at_mesh (h : k ≤ r) (q : Fin k → Grid) (m : ℕ) {T : X → 𝓞 ℚ} (nt : T ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ u, S.pay m (L.map (points h q)) T (period n,u) =
      chargeAt L S h q m T u := by
  apply (eventually_all.mpr fun i => eventually_ge_atTop (coordinateLevel (down h q m i))).mono
  intro n hn u
  exact read_down L S h q m n (fun i => (hn i).trans (Nat.le_succ _)) u nt

lemma issued (h : k ≤ r) (q : Fin k → Grid)
    {T U : X → 𝓞 ℚ} (nz : S.ρ ∘ U ≠ 0) (eq : S.ρ ∘ T = S.ρ ∘ U)
    (b : ℕ) {m : ℕ} (hm : Budget.depth (display h q) b (Nat.card X) ≤ m) :
    ∀ᶠ u in plus S.Z, chargeAt L S h q m T u ≤ chargeAt L S h q m U u + ε b := by
  have ok := (Probe.level S.Z).mp (applicable L S h q nz eq b hm)
  have cofinal : Tendsto period atTop atTop := tendsto_atTop_mono period_ge tendsto_id
  obtain ⟨n,t,u,g⟩ := ((at_mesh L S h q m (S.lifted (eq.symm ▸ nz : S.ρ ∘ T ≠ 0))).and
    ((at_mesh L S h q m (S.lifted nz)).and (cofinal.eventually ok))).exists
  filter_upwards [g] with z hz
  rwa [t z,u z] at hz

include h ok in
lemma charged {T : X → 𝓞 ℚ} (nt : T ≠ 0) {d : ℕ} (hr : MeshBudget.depth (Nat.card X) d ≤ r)
    (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in plus S.Z, chargeAt L S h q m T u ≤
      u.H (ticket (L.map x) (S.j ∘ T)) + ε d + δ := by
  have both := (Probe.level S.Z).mp ((move_error h ok L S nt hr m (half_pos hd)).and
    (S.original m (L.map x) nt (half_pos hd)))
  have cofinal : Tendsto period atTop atTop := tendsto_atTop_mono period_ge tendsto_id
  obtain ⟨n,t,c⟩ := ((at_mesh L S h q m nt).and (cofinal.eventually both)).exists
  filter_upwards [c] with u hu
  obtain ⟨a,b⟩ := hu
  rw [t u] at a
  linarith only [(abs_le.mp a).1,b]

end
end ExactPrice.Offset.Low
end
